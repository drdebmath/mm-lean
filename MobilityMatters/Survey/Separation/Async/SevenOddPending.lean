module

public import MobilityMatters.Survey.Separation.Async.SevenOddHeld

@[expose] public section

/-!
# Odd teams with one wrong call pending: the end within six epochs, or the final phase (our revised program, seventh revision)

Hub task 7449, after tasks 7426 (`SevenOddHeld.lean`: every odd team separates if `LooseEnds` holds) and 7442 (`SevenOddLoose.lean`: the leader can
serve again while a wrong call is pending).  This is about **OUR** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm; its signals and the final phase, pp. 187-188), never about the printed program.
No survey row is booked here.  `LooseEnds` **stays open**, also for `n = 5`.

## Setting

Odd `n ≥ 5`, so also `n = 5`.  The leader `l` sees the places of a service under a level `v` (`SevenSpanOdd.Srv`): each follower is at the height `v`,
or on its right row under `v`, or it is the one that the leader signals to.  All robots rest but one follower `a`.  The target of `a` is **below its
right row** under `v` and not below the lowest row: an old call for a wrong rank, perhaps with a move that will stop early.

## Results

* `one_pending`: within **six epochs** the start is over, or all robots rest, near the old row, **or** the state `Served` occurs: the leader is on the
  middle column, all others rest on their right rows, and `a` is not above its right row.
* `one_pending_colour`: if all other followers have **one colour** and the target of `a` is more than `1/4` below its right row, there is no exception.
  A whole move for a higher rank under the same level ends at least `1` below the right row.
* `held_one`, `held_colour`: the same from a state `SevenOddEnter.Held` at its time `t₁`.  The level is then proved to be at most the old row `ρ` and at
  most `1/2` below it (`held_level`).
* `held_five`: `held_colour` for five robots if `a` and the leader are the only two robots of their colour.

## Why

Two other followers are never called at the same time, and two resting ones of different ranks fix the level `v` for every view.  So a second good service
needs `a` exactly on its right row, and it cannot stay there: its target is lower.  This is the way in which the case `SevenOddLoose.call_while_pending`
ends.  In all other views the leader breaks or is quiet.  If it breaks while somebody is called, it goes to the state `SevenOddHeld.Ex` for ever.
Else the state `Pe` stays, and by the argument of 7426 no such run has six epochs.

`Pe` can end only when the leader is back on the middle column and all others are served (`Served`): then the last signals of the final phase begin, and
with others of two colours they can move followers again.  If the others have one colour, that is the highest rank, `a` has the rank of the leader,
and there are only two ranks (`Se.ranks`).  Then each last signal tells a follower the place that it has (`Se.no_last`), the leader does not go below the
right row of `a`, and the state `Se` stays to the end.

## Status

| statement | status | hypotheses |
|---|---|---|
| `one_pending` | PROVED | odd `n ≥ 5`, two colours, `0 < δ`, admitted run, a frame at `s`, the places of a service under `v`, `v ≤ ρ ≤ v + 1/2`, all but `a ≠ l` rest, lowest row `≤` target of `a` `≤` its place, target below its right row; the state `Served` is an alternative of the conclusion |
| `one_pending_colour` | PROVED | the same, all followers but `a` of one colour, target more than `1/4` below the right row |
| `held_one` | PROVED | odd `n ≥ 5`, two colours, `0 < δ`, admitted run, a frame at `s`, `Held`, at `t₁` the places of a service under `v`, all but `a ≠ l` rest, lowest row `≤` target of `a` `<` right row; `Served` is an alternative of the conclusion |
| `held_colour` | PROVED | the same, all followers but `a` of one colour, target more than `1/4` below the right row |
| `held_five` | PROVED | the same for `n = 5`, the colour of `a` is that of `l` and of no other robot |
| one pending follower, after `Served`, others of two or more colours, also for `n = 5` | OPEN | |
| two pending followers, also for `n = 5` | OPEN | |
| `SevenOddHeld.LooseEnds`, also for `n = 5` | OPEN | |

Limits.  The places of a service at `t₁` are a **hypothesis**: `Held` says only that the leader has a good view, and a good view can also be the
view of a finished phase.  That the target of `a` is not below the lowest row **under the level of `t₁`** is a hypothesis too.  In `held_*` the conclusion counts from the time `s` of the frame, since the start may be over before `t₁`.
"All robots rest" is said of one moment.  It is not proved here that a run reaches the hypotheses of `held_colour`.

## Search

No new search was run for this file.  The search of task 7442 (`SevenOddLoose.lean`; five robots, one planted wrong call, long double, evidence only)
is where the case came from.  Two pending wrong calls have not been searched.

Import closure: 120 modules (limit 136), by `scripts/check_closure.py`.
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

namespace SevenOddPending

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out foll_iff same_col fourth sig_facts own_mid)
open SevenSpanMid (rr row_eq rr_one Gd Pat Mv nat_near foll_zero LastSig)
open SevenMixed (Snd Turn)
open SevenOddHeld (Brk Sd lead_see rad Dn Pin Cu Fix Three3 Ex Keep way_ray rad_eq gd_two lev pat_no Going)

/-! ## Colours and last signals while `a` is pending -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g q : Fin n} {z p : ℝ × ℝ}
  {v ρ Ξ β t M θ : ℝ} {k : ℕ}

/-- **What the colours of the others give**, `a` not of the highest rank: two of them have different ranks, or all of them have the highest rank. -/
def Kin (col : Fin n → Fin m) (l a : Fin n) : Prop :=
  (∃ p q, (p ≠ l ∧ p ≠ a) ∧ (q ≠ l ∧ q ≠ a) ∧ rr col p ≠ rr col q ∧ rr col a < (palette col).card) ∨
    ∃ r : ℕ, (∀ j, j ≠ l → j ≠ a → rr col j = r) ∧ rr col a < r ∧ (palette col).card ≤ r

/-- The highest rank occurs. -/
theorem top_rank (col : Fin n → Fin m) (j : Fin n) : ∃ g, rr col g = (palette col).card := by
  obtain ⟨c, hc, hk⟩ := SevenManyLooks.rk_onto (palette col) (k := (palette col).card)
    ((rk_pos (mem_palette col j)).trans (rk_le _ _)) le_rfl
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hc
  exact ⟨g, hk⟩

theorem kin_of (C : Fix col x y e l) (h : rr col a < (palette col).card) : Kin col l a := by
  by_cases h2 : ∃ p q, (p ≠ l ∧ p ≠ a) ∧ (q ≠ l ∧ q ≠ a) ∧ rr col p ≠ rr col q
  · obtain ⟨p, q, h1, h3, h4⟩ := h2; exact .inl ⟨p, q, h1, h3, h4, h⟩
  push Not at h2
  obtain ⟨j₀, j1, j2, -⟩ := fourth C.hn l a a
  have all : ∀ j, j ≠ l → j ≠ a → rr col j = rr col j₀ := fun j h1 h3 => h2 j j₀ ⟨h1, h3⟩ ⟨j1, j2⟩
  have hne : rr col a ≠ rr col j₀ := fun h' => by
    obtain ⟨p, q, hp, hq, hpq⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
    have key : ∀ j, j ≠ l → rr col j = rr col j₀ := fun j hj => by
      by_cases h3 : j = a
      · rw [h3]; exact h'
      · exact all j hj h3
    exact hpq ((key p hp).trans (key q hq).symm)
  have hl : rr col l = rr col a := by
    obtain ⟨j, j3, j4⟩ := C.tw a
    have ej : rr col j = rr col a := by unfold rr; rw [j4]
    by_cases h3 : j = l
    · rw [← h3]; exact ej
    · exact absurd (ej.symm.trans (all j h3 j3)) hne
  obtain ⟨g, hg⟩ := top_rank col l
  have hj : rr col j₀ = (palette col).card := by
    by_cases h1 : g = l
    · rw [h1, hl] at hg; exact absurd hg h.ne
    by_cases h3 : g = a
    · rw [h3] at hg; exact absurd hg h.ne
    · rw [← all g h1 h3]; exact hg
  exact .inr ⟨_, all, by rw [hj]; exact h, hj.ge⟩

/-- There is a robot besides four. -/
theorem fifth (hn : 5 ≤ n) (a b c d : Fin n) : ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d := by
  have h : (({a, b, c, d} : Finset (Fin n))).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_four (by omega)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact ⟨j, hj⟩

/-- **Somebody still has to come down**: one of the others is on `v`, or all of them are on their rows and `a` is above its right row. -/
def Hf (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop :=
  (∃ f, f ≠ l ∧ f ≠ a ∧ (x f).2 = v) ∨ (∀ j, j ≠ l → j ≠ a → (x j).2 = rowOf col v j) ∧ rowOf col v a < (x a).2

/-- Three followers are not equally far out. -/
theorem no_three (C : Fix col x y e l) (hi : i ≠ l) (h : ∀ j, j ≠ l → j ≠ a → j ≠ i → |(x j).1| = |(x i).1|) : False := by
  have all : ∀ j, j ≠ l → j ≠ a → j ≠ i → (x j).1 = -(x i).1 := fun j j1 j2 j3 =>
    (SevenSpanMid.abs_cases C.ho C.hn C.hc C.hl j1 hi (h j j1 j2 j3)).resolve_left j3
  obtain ⟨j, j1, j2, j3⟩ := fourth C.hn l a i
  obtain ⟨j', j1', j2', j3', j4⟩ := fifth C.hn l a i j
  exact j4 (same_col C.hc (C.inn j1') (C.inn j1) ((all j' j1' j2' j3').trans (all j j1 j2 j3).symm))

/-- If the others are on their rows for `v`, a pattern of all followers is that of `v`. -/
theorem pat_level (C : Fix col x y e l) (hal : a ≠ l) (hd : ∀ j, j ≠ l → j ≠ a → (x j).2 = rowOf col v j)
    (h : Pat col x (fun j => j ≠ l ∧ j ≠ a) M) : M = v - 1 / 2 := by
  obtain ⟨g, g1, g2, g3⟩ := h.exact C.ho C.hn C.hc C.hl hal
  rw [hd g g1 g2, row_eq] at g3; linarith

/-- **The leader on the middle column reads no pattern** as long as somebody has to come down. -/
theorem no_pattern (C : Fix col x y e l) (K : Kin col l a) (hal : a ≠ l) (hg : ∀ j, j ≠ l → j ≠ a → Gd col x v j) (ha : (x a).2 ≤ v)
    (hf : Hf col x l v a) (h : Pat col x (fun j => j ≠ l) M) : False := by
  rcases hf with ⟨f, f1, f2, f3⟩ | ⟨hd, hr⟩
  swap
  · obtain rfl := pat_level C hal hd (h.mono fun j hj => hj.1)
    have := (h.1 a hal).2
    rw [row_eq] at hr; linarith
  rcases K with ⟨p, q, ⟨p1, p2⟩, ⟨q1, q2⟩, hpq, -⟩ | ⟨r, hr, har, -⟩
  · exact pat_no h p1 q1 f1 (hg p p1 p2) (hg q q1 q2) hpq (by rw [f3]; linarith)
  · have h1 := (h.1 f f1).2
    have h3 := (h.1 a hal).1
    rw [hr f f1 f2, f3] at h1
    have : ((rr col a : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast har
    linarith

/-- **The level is `v`** as long as somebody has to come down. -/
theorem same_level (hn : 5 ≤ n) (K : Kin col l a) (hal : a ≠ l) (hg : ∀ j, j ≠ l → j ≠ a → Gd col x v j) (ha : (x a).2 ≤ v)
    (hf : Hf col x l v a) (h : ∀ j, j ≠ l → Gd col x Ξ j) : Ξ = v := by
  rcases K with ⟨p, q, ⟨p1, p2⟩, ⟨q1, q2⟩, hpq, -⟩ | ⟨r, hr, har, -⟩
  · exact gd_two (hg p p1 p2) (hg q q1 q2) (h p p1) (h q q1) hpq
  rcases hf with ⟨f, f1, f2, f3⟩ | ⟨hd, hra⟩
  swap
  · obtain ⟨b, b1, b2, -⟩ := fourth hn l a a
    have h1 := h b b1
    have h3 := h a hal
    have h4 := hd b b1 b2
    have ra := rr_one col a
    have : ((rr col a : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast har
    simp only [Gd, row_eq] at h1 h3 h4 hra
    rw [hr b b1 b2] at h1 h4
    rcases h1 with h1 | h1
    · rcases h3 with h3 | h3 <;> linarith
    · linarith
  · have hr1 := rr_one col f
    have h1 := h f f1
    have h3 := h a hal
    simp only [Gd, row_eq] at h1 h3
    rw [hr f f1 f2] at h1 hr1
    have : ((rr col a : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast har
    rcases h1 with h1 | h1
    · exact h1.symm.trans f3
    · rcases h3 with h3 | h3 <;> linarith

/-- **No follower gets a last signal** as long as somebody has to come down. -/
theorem last_none (C : Fix col x y e l) (K : Kin col l a) (hal : a ≠ l) (hg : ∀ j, j ≠ l → j ≠ a → Gd col x v j)
    (hv : ∀ j, j ≠ l → (x j).2 ≤ v) (hw : y a = x a → (x a).2 < rowOf col v a) (hf : Hf col x l v a)
    (hi : i ≠ l) (hyi : y i = x i) (h : LastSig col x l i z M k) : z = x i := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h.k1
  have P : ∀ j, j ≠ l → j ≠ i → M - rr col j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ M - rr col j := fun j h1 h3 => h.pat.1 j ⟨h1, h3⟩
  obtain ⟨o1, o2⟩ := h.own
  rcases hf with ⟨f, f1, f2, f3⟩ | ⟨hd, hra⟩
  swap
  · exfalso
    have hia : i ≠ a := fun h' => by
      subst h'; exact lt_asymm hra (hw hyi)
    have h1 := (P a hal fun h' => hia h'.symm).2
    rw [row_eq] at hra
    have hx := hd i hi hia
    have low : M ≤ v - 1 / 4 := by
      obtain ⟨b, b1, b2, b3⟩ := fourth C.hn l a i
      have := (P b b1 b3).1
      rw [hd b b1 b2, row_eq] at this; linarith
    rw [row_eq] at hx
    have hoff : (x i).2 ≠ M - k := fun h' => by
      have e1 : (k : ℝ) - rr col i = M - v + 1 / 2 := by linarith
      have h3 : rr col i < k := by
        have : ((rr col i : ℕ) : ℝ) < k := by linarith
        exact_mod_cast this
      have h4 : ((rr col i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h3
      linarith
    refine no_three (a := a) C hi fun j j1 j2 j3 => h.pair hoff j j1 j3 fun h' => ?_
    rw [hd j j1 j2, row_eq] at h'; linarith
  have up : ∀ j, j ≠ l → j ≠ a → j ≠ i → (x j).2 = v := fun j j1 j2 j3 => (hg j j1 j2).resolve_right fun hr => by
    have := (P j j1 j3).1
    rw [hr, row_eq] at this
    by_cases hfi : f = i
    · subst hfi; linarith
    · linarith [(P f f1 hfi).2, rr_one col f]
  rcases K with ⟨p, q, ⟨p1, p2⟩, ⟨q1, q2⟩, hpq, hκ⟩ | ⟨r, hr, har, hκ⟩
  swap
  · -- the others have one colour, of the highest rank
    exfalso
    have har' : ((rr col a : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast har
    obtain ⟨j, j1, j2, j3⟩ := fourth C.hn l a i
    have hj := (P j j1 j3).2
    rw [up j j1 j2 j3, hr j j1 j2] at hj
    by_cases hia : i = a
    · subst hia
      have hk : (k : ℝ) ≤ r := by exact_mod_cast h.k2.trans hκ
      have := hw hyi
      rw [row_eq] at this
      linarith [rr_one col i]
    · linarith [(P a hal fun h' => hia h'.symm).1, hv a hal]
  by_cases hia : i = a
  · exfalso; subst hia
    exact pat_no h.pat ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨f1, f2⟩ (hg p p1 p2) (hg q q1 q2) hpq (by rw [f3]; linarith)
  obtain ⟨q', c1, c2, c3, c4⟩ : ∃ q', q' ≠ l ∧ q' ≠ a ∧ q' ≠ i ∧ rr col q' ≠ rr col i := by
    by_cases h1 : p = i
    · exact ⟨q, q1, q2, fun h3 => hpq (by rw [h1, h3]), fun h3 => hpq (by rw [h1, h3])⟩
    by_cases h3 : q = i
    · exact ⟨p, p1, p2, h1, fun h4 => hpq (by rw [h3, h4])⟩
    by_cases h4 : rr col p = rr col i
    · exact ⟨q, q1, q2, h3, fun h5 => hpq (h4.trans h5.symm)⟩
    · exact ⟨p, p1, p2, h1, h4⟩
  have uq := up q' c1 c2 c3
  obtain ⟨Pq, Pq'⟩ := P q' c1 c3
  have same : ∀ j, j ≠ l → j ≠ a → j ≠ i → rr col j = rr col q' := fun j j1 j2 j3 => by
    obtain ⟨b1, b2⟩ := P j j1 j3
    rw [up j j1 j2 j3] at b1 b2
    exact nat_near (by linarith) (by linarith)
  rcases hg i hi hia with hx | hx
  swap
  · exfalso
    rw [row_eq] at hx
    have h1 : rr col q' + rr col i < k := by
      have : ((rr col q' : ℝ)) + rr col i < k := by linarith
      exact_mod_cast this
    have h3 : ((rr col q' : ℝ)) + rr col i + 1 ≤ k := by exact_mod_cast h1
    linarith
  have hk : k = rr col q' := nat_near (by linarith) (by linarith)
  refine Prod.ext h.side ?_
  by_cases hz : z.2 < (x i).2
  · -- a mate of `i` is missing, unless it is `a`, and then the highest rank does not occur
    exfalso
    obtain ⟨d1, -⟩ := h.down hz
    obtain ⟨j, j1, j2⟩ := C.tw i
    have ej : rr col j = rr col i := by unfold rr; rw [j2]
    have hjl : j ≠ l := fun h' => c4 (hk.symm.trans (d1.trans (by rw [← h']; exact ej)))
    have hja : j = a := by
      by_contra hja; exact c4 ((same j hjl hja j1).symm.trans ej)
    have ea : rr col a = rr col i := by rw [← hja]; exact ej
    have hle : rr col q' ≤ rr col a := by
      by_contra hlt
      have : ((rr col a : ℕ) : ℝ) + 1 ≤ rr col q' := by exact_mod_cast not_le.1 hlt
      linarith [(P a hal fun h' => hia h'.symm).1, hv a hal]
    obtain ⟨g, hG⟩ := top_rank col l
    by_cases h1 : g = l
    · rw [h1, ← d1, hk] at hG; omega
    by_cases h3 : g = a
    · rw [h3] at hG; omega
    by_cases h4 : g = i
    · rw [h4, ← ea] at hG; omega
    · rw [same g h1 h3 h4] at hG; omega
  · have hM : M - k = v := by
      by_contra hne
      have hoff : (x i).2 ≠ M - k := by rw [hx]; exact fun h' => hne h'.symm
      exact no_three (a := a) C hi fun j j1 j2 j3 =>
        h.pair hoff j j1 j3 (by rw [up j j1 j2 j3, same j j1 j2 j3, ← hk]; exact fun h' => hne h'.symm)
    refine le_antisymm ?_ (not_lt.1 hz)
    linarith [h.new.2]

/-! ## The state while `a` is pending -/

/-- **One wrong call is pending, the leader is in service or leaves the circle of the signals.**  The target of `a` is below its right row under `v`.
All others rest on `v` or on their rows, but one can be called.  `ld`: the leader goes outwards, or it is on the ray to a signal point, or on the middle
column. -/
structure Pe (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) (θ : ℝ) : Prop where
  ba : SevenOddHeld.Base col x y l v
  al : a ≠ l
  th : 0 ≤ θ
  wr : (y a).2 < rowOf col v a - θ
  an : ∀ j, j ≠ l → j ≠ a → Pin col x y v j ∨ Cu col x y l v j
  dp : (∃ j, (j ≠ l ∧ j ≠ a) ∧ (Dn col x y v j ∨ Cu col x y l v j)) → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2
  ld : ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun j => (j ≠ l ∧ j ≠ a) ∧ Dn col x y v j) x) ∨
    (∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t ∧
      y l = onWay 0 v (signalFor col x 0 v q) t' ∧ (t = 1 → t' = 1 ∨ (q ≠ a ∧ Dn col x y v q) ∨ q = a ∧ (x a).2 ≤ rowOf col v a)) ∨
    ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2))

/-- **The leader is on the middle column, all followers but `a` rest on their rows, and `a` is not above its right row**: only from here a final phase can
start. -/
def Served (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop :=
  (x l).1 = 0 ∧ (∀ j, j ≠ l → j ≠ a → Dn col x y v j) ∧ (x a).2 ≤ rowOf col v a

namespace Pe

variable (I : Pe col x y l v a θ) (C : Fix col x y e l)
include I

theorem wr0 : (y a).2 < rowOf col v a := by linarith [I.wr, I.th]

theorem kin (C : Fix col x y e l) : Kin col l a := kin_of C (by
  have h1 := (I.ba.fo a I.al).1
  have h3 := I.wr0
  rw [row_eq] at h3
  have : ((rr col a : ℕ) : ℝ) < (palette col).card := by linarith
  exact_mod_cast this)

/-- Two of the others rest, both different from `i`, if at most `i` is called. -/
theorem pins (hn : 5 ≤ n) (i : Fin n) (hi : ∀ j, j ≠ l → Cu col x y l v j → j = i) :
    ∃ b d, (b ≠ l ∧ b ≠ a) ∧ (d ≠ l ∧ d ≠ a) ∧ b ≠ i ∧ d ≠ i ∧ b ≠ d ∧ Pin col x y v b ∧ Pin col x y v d := by
  obtain ⟨b, b1, b2, b3⟩ := fourth hn l a i
  obtain ⟨d, d1, d2, d3, d4⟩ := fifth hn l a i b
  exact ⟨b, d, ⟨b1, b2⟩, ⟨d1, d2⟩, b3, d3, d4.symm, (I.an b b1 b2).resolve_right fun h => b3 (hi b b1 h),
    (I.an d d1 d2).resolve_right fun h => d3 (hi d d1 h)⟩

omit I in
/-- On the middle column nobody is called. -/
theorem no_cu (C : Fix col x y e l) (h0 : (x l).1 = 0) (hj : j ≠ l) : ¬ Cu col x y l v j :=
  fun ⟨_, _, k1, k2, k3, _⟩ => (C.facts hj k1 k2 k3).2.2.2.1 h0

theorem gd (C : Fix col x y e l) (h0 : (x l).1 = 0) (h1 : j ≠ l) (h3 : j ≠ a) : Pin col x y v j :=
  (I.an j h1 h3).resolve_right (no_cu C h0 h1)

/-- If the state is not `Served`, one of the others is on `v`, or all are on their rows and `a` is above its right row. -/
theorem high (C : Fix col x y e l) (hS : ¬ Served col x y l v a) (h0 : (x l).1 = 0) : Hf col x l v a := by
  by_cases hno : ∃ f, f ≠ l ∧ f ≠ a ∧ (x f).2 = v
  · exact .inl hno
  push Not at hno
  have h := fun j h1 h3 => (I.gd C h0 (j := j) h1 h3).2.resolve_left (hno j h1 h3)
  exact .inr ⟨h, not_le.1 fun h' => hS ⟨h0, fun j h1 h3 => ⟨(I.gd C h0 h1 h3).1, h j h1 h3⟩, h'⟩⟩

include C

theorem lt25 (h : Mv x y x') (hlt : |(x' l).1| < 2 / 5) : |(x l).1| < 2 / 5 := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  rcases I.ld with ⟨-, h1⟩ | ⟨q, hq, t, t', t0, t1, -, -, h1, -⟩ | ⟨h1, -⟩
  · rw [hβ] at hlt; exact ((h1.way b0 b1).1 hlt).1
  · linarith [(C.ray hq t0 t1 h1).2.2.2]
  · rw [h1, abs_zero]; norm_num

/-- **A move keeps `Pe`.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Pe col x' y l v a θ ∧ Keep col x y x' y l v := by
  have cu : ∀ {j}, j ≠ l → Cu col x y l v j → Cu col x' y l v j := fun {j} hj ⟨h1, k, k1, k2, k3, k4⟩ => by
    have hx := h.fix h1
    exact ⟨by rw [hx]; exact h1, k, k1, k2, by rw [hx, C.same C' hj]; exact k3, k4⟩
  have dn : ∀ {j}, Dn col x y v j → Dn col x' y v j := fun {j} ⟨h1, h3⟩ => by
    have hx := h.fix h1
    exact ⟨by rw [hx]; exact h1, by rw [hx]; exact h3⟩
  have dn' : ∀ {j}, j ≠ l ∧ j ≠ a → Dn col x' y v j → Dn col x y v j ∨ Cu col x y l v j := fun {j} hj hd => by
    refine (I.an j hj.1 hj.2).imp_left fun h' => ⟨h'.1, ?_⟩
    rw [← h.fix h'.1]; exact hd.2
  have hs : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun {q} hq => by unfold signalFor; rw [C.same C' hq]
  refine ⟨⟨I.ba.move h, I.al, I.th, I.wr, fun j h1 h3 => ?_, fun ⟨j, hj, hd⟩ hlt => ?_, ?_⟩, fun j hj hd => ?_, fun hyl _ => ?_⟩
  · rcases I.an j h1 h3 with h' | h'
    · have hx := h.fix h'.1
      exact .inl ⟨by rw [hx]; exact h'.1, by unfold Gd; rw [hx]; exact h'.2⟩
    · exact .inr (cu h1 h')
  · rcases hd with hd | ⟨h1, k, k1, k2, k3, -⟩
    · obtain ⟨p1, p2⟩ := I.dp ⟨j, hj, dn' hj hd⟩ (I.lt25 C h hlt)
      exact ⟨h.ge p1 p2, p2⟩
    · have := (C'.facts hj.1 k1 k2 k3).2.2.1
      exact ⟨this.le, by rw [h1]; exact this.le⟩
  · obtain ⟨β, b0, b1, hβ⟩ := h l
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
    rcases I.ld with ⟨h0, h1⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h0, h1⟩
    · left
      by_cases hyl : y l = x l
      · have hx := h.fix hyl
        rw [hyl, hx]
        exact ⟨h0, Out.self h0⟩
      · have hm := h1.move b0 b1
        rw [← hβ] at hm
        refine ⟨fun h' => ?_, hm.mono fun j ⟨hj, hd⟩ => ?_⟩
        · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
        · have hd := (dn' hj hd).resolve_right fun h' => hyl h'.1
          exact ⟨⟨hj, hd⟩, h.fix hd.1⟩
    · refine .inr (.inl ⟨q, hq, t + β * (t' - t), t', ?_, ?_, t0', t1', ?_, ?_, fun ht => ?_⟩)
      · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
      · rw [hs hq, hβ, ← way_ray, ← h1, ← h3]
      · rw [hs hq]; exact h3
      · rcases t1.lt_or_eq with ht1 | ht1
        · left
          rcases b1.lt_or_eq with hb | hb
          · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
          · rw [hb] at ht; linarith
        · rcases h4 ht1 with h' | ⟨h', h5⟩ | ⟨h', h5⟩
          · exact .inl h'
          · exact .inr (.inl ⟨h', dn h5⟩)
          · exact .inr (.inr ⟨h', h.le h5 I.wr0.le⟩)
    · by_cases h0' : (x' l).1 = 0
      · refine .inr (.inr ⟨h0', h1.imp_right fun h1 => ?_⟩)
        rw [hβ]; show _ = (x l).2 + β * ((y l).2 - (x l).2); rw [h1]; ring
      · left
        have h1 : (y l).2 = (x l).2 := h1.resolve_left fun h1 => h0' (by rw [e1, h0, h1]; ring)
        exact ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 h1 (by rw [← hβ]; exact h0')⟩
  · rcases hd with hd | hd
    · exact .inl (by rw [h.fix hd]; exact hd)
    · exact .inr (cu hj hd)
  · have hx := h.fix hyl
    exact ⟨by rw [hx]; exact hyl, hx, fun j hj hd => cu hj hd⟩

omit C in
theorem same_state (hy : y' = y) : Pe col x y' l v a θ ∧ Keep col x y x y' l v := by
  subst hy; exact ⟨I, fun _ _ h => h, fun h _ => ⟨h, rfl, fun _ _ h => h⟩⟩

/-- **A follower looks.** -/
theorem foll_look (hS : ¬ Served col x y l v a) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    (Pe col x y' l v a θ ∧ Keep col x y x y' l v) ∨ ∃ g b d, Ex col x y' l v g b d := by
  have hyl : y' l = y l := hy l hi.symm
  have still : y' i = x i → (Pe col x y' l v a θ ∧ Keep col x y x y' l v) := fun h => I.same_state (funext fun j => by
    by_cases hj : j = i
    · rw [hj, h, hyi]
    · exact hy j hj)
  by_cases h0 : (x l).1 = 0
  · left
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, h⟩
    · exact still h
    exact still (last_none C (I.kin C) I.al (fun j h1 h3 => (I.gd C h0 h1 h3).2) (fun j hj => (I.ba.fo j hj).2.2)
      (fun h' => by rw [← h']; exact I.wr0) (I.high C hS h0) hi hyi h)
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (still h)
  obtain ⟨c1, c2, c3, -, c5⟩ := C.facts hi k1 k2 k3
  have hci : ∀ j, j ≠ l → Cu col x y l v j → j = i := fun j hj ⟨_, k', k1', k2', k3', _⟩ => (C.dec hj hi k1' k2' k1 k2 k3' k3).1
  obtain ⟨b, d, hb, hd, bi, di, bd, pb, pd⟩ := I.pins C.hn i hci
  have dpa : ∀ {b}, b ≠ l ∧ b ≠ a → Pin col x y v b → (x b).2 = rowOf col v b → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2 :=
    fun {b} hb pb h => I.dp ⟨b, hb, .inl ⟨pb.1, h⟩⟩ (by linarith)
  obtain rfl : Ξ = v := lev pb.2 (hG b hb.1 bi) c3.le c2.le I.ba.xl.2 fun h => (dpa hb pb h).1
  have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have hB : SevenOddHeld.Base col x y' l Ξ := I.ba.follow hi hy (by unfold row at z2; linarith) z3
  by_cases hr : y l = x l
  · left
    have ci : Cu col x y' l Ξ i := ⟨hyl.trans hr, k, k1, k2, k3, z2⟩
    have cu : ∀ {j}, j ≠ l → Cu col x y l Ξ j → Cu col x y' l Ξ j := fun {j} hj h => by rw [hci j hj h]; exact ci
    refine ⟨⟨hB, I.al, I.th, ?_, fun j h1 h3 => ?_, fun _ _ => ⟨c3.le, by rw [hyl, hr]; exact c3.le⟩, .inl ⟨h0, ?_⟩⟩,
      fun j hj h => ?_, fun _ _ => ⟨hyl.trans hr, rfl, fun j hj h => cu hj h⟩⟩
    · by_cases h : a = i
      · subst h
        exact z3.trans_lt (by rw [← hyi]; exact I.wr)
      · rw [hy a h]; exact I.wr
    · by_cases h : j = i
      · rw [h]; exact .inr ci
      · exact (I.an j h1 h3).imp (fun h' => ⟨by rw [hy j h]; exact h'.1, h'.2⟩) (cu h1)
    · rw [hyl, hr]; exact Out.self h0
    · by_cases h' : j = i
      · rw [h']; exact .inr ci
      · exact h.imp (fun h => by rw [hy j h']; exact h) (cu hj)
  · rcases I.ld with ⟨-, h1⟩ | ⟨q, hq, t, t', t0, t1, -, -, h1, h3, h4⟩ | ⟨h1, -⟩
    · right
      refine ⟨i, b, d, hB, hi, hb.1, hd.1, bi, di, bd, ⟨by rw [hy b bi]; exact pb.1, pb.2⟩, ⟨by rw [hy d di]; exact pd.1, pd.2⟩, h0, ?_, c1.ge, ?_,
        fun _ => ⟨k, k1, k2, k3⟩, fun h _ => ⟨c3.le, ?_⟩⟩
      · rw [hyl]
        refine h1.mono fun j ⟨hj, hd'⟩ => ⟨?_, rfl⟩
        rcases hj with rfl | rfl
        · exact ⟨hb, by rw [← hy j bi]; exact hd'.1, hd'.2⟩
        · exact ⟨hd, by rw [← hy j di]; exact hd'.1, hd'.2⟩
      · rw [hyl]; exact not_le.1 fun h => hr (rad_eq h1 c2 c1 h)
      · rw [hyl]
        rcases h with h | h
        · exact (dpa hb pb h.2).2
        · exact (dpa hd pd h.2).2
    · -- the leader is still on the signal point and goes home
      have e := (C.ray hq t0 t1 h1).1
      rw [c1] at e
      have ht : t = 1 := by nlinarith
      have h4 := (h4 ht).resolve_left fun ht' => hr (by rw [h1, h3, ht, ht'])
      left
      rw [ht, onWay_one] at h1
      obtain ⟨rfl, rfl⟩ := C.dec hq hi (rk_pos (mem_palette col q)) (rk_le _ _) k1 k2 h1 k3
      rcases h4 with ⟨-, hd'⟩ | ⟨rfl, h5⟩
      · refine still (Prod.ext z1 (le_antisymm z3 ?_))
        rw [hd'.2]; exact z2
      · exfalso
        have h6 := I.wr0
        rw [hyi] at h6
        have h7 : rowOf col Ξ q ≤ (x q).2 := r1
        linarith
    · exact absurd h1 h0

/-- **The leader looks.** -/
theorem lead_look (hS : ¬ Served col x y l v a) (hrest : y ≠ x) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    (Pe col x y' l v a θ ∧ Keep col x y x y' l v) ∨ ∃ g b d, Ex col x y' l v g b d := by
  have hB := I.ba
  have still : y' l = x l → (Pe col x y' l v a θ ∧ Keep col x y x y' l v) := fun h => I.same_state (funext fun j => by
    by_cases hj : j = l
    · rw [hj, h, hyl]
    · exact hy j hj)
  by_cases hz : y' l = x l
  · exact .inl (still hz)
  obtain ⟨j₀, j1, j2⟩ : ∃ j, j ≠ l ∧ y j ≠ x j := by
    by_contra hno
    push Not at hno
    exact hrest (funext fun j => by
      by_cases hj : j = l
      · rw [hj]; exact hyl
      · exact hno j hj)
  obtain ⟨c, hc⟩ : ∃ c, ∀ j, j ≠ l → Cu col x y l v j → j = c := by
    by_cases h : ∃ c, c ≠ l ∧ Cu col x y l v c
    · obtain ⟨c, h1, h3⟩ := h; exact ⟨c, fun j hj h => C.cu_one hj h1 h h3⟩
    · exact ⟨l, fun j hj h' => absurd ⟨j, hj, h'⟩ h⟩
  obtain ⟨b, d, hb, hd, bc, dc, bd, pb, pd⟩ := I.pins C.hn c hc
  have dpa : ∀ {b}, b ≠ l ∧ b ≠ a → Pin col x y v b → (x b).2 = rowOf col v b → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 :=
    fun {b} hb pb h hlt => (I.dp ⟨b, hb, .inl ⟨pb.1, h⟩⟩ hlt).1
  have dn : ∀ {j}, j ≠ l → Dn col x y v j → Dn col x y' v j := fun {j} hj h => ⟨by rw [hy j hj]; exact h.1, h.2⟩
  have dn' : ∀ {j}, j ≠ l → Dn col x y' v j → Dn col x y v j := fun {j} hj h => ⟨by rw [← hy j hj]; exact h.1, h.2⟩
  have nc' : ∀ {j}, ¬ Cu col x y' l v j := fun {j} h => hz h.1
  -- the new state, if all calls are over
  have build : (∀ j, j ≠ l → Cu col x y l v j → Dn col x y v j) → SevenOddHeld.Base col x y' l v →
      ((∃ j, (j ≠ l ∧ j ≠ a) ∧ Dn col x y v j) → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (y' l).2) →
      (((x l).1 ≠ 0 ∧ Out (x l) (y' l) (fun j => (j ≠ l ∧ j ≠ a) ∧ Dn col x y' v j) x) ∨
        (∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t ∧
          y' l = onWay 0 v (signalFor col x 0 v q) t' ∧
            (t = 1 → t' = 1 ∨ (q ≠ a ∧ Dn col x y' v q) ∨ q = a ∧ (x a).2 ≤ rowOf col v a)) ∨
        ((x l).1 = 0 ∧ ((y' l).1 = 0 ∨ (y' l).2 = (x l).2))) → Pe col x y' l v a θ ∧ Keep col x y x y' l v := fun h1 h2 h3 h4 => by
    refine ⟨⟨h2, I.al, I.th, by rw [hy a I.al]; exact I.wr, fun j j3 j4 => .inl ?_, fun ⟨j, hj, h⟩ hlt => ?_, h4⟩, fun j hj h => ?_, fun _ hw => ?_⟩
    · rcases I.an j j3 j4 with h | h
      · exact ⟨by rw [hy j j3]; exact h.1, h.2⟩
      · exact ⟨by rw [hy j j3]; exact (h1 j j3 h).1, .inr (h1 j j3 h).2⟩
    · have h := dn' hj.1 (h.resolve_right nc')
      exact ⟨(I.dp ⟨j, hj, .inl h⟩ hlt).1, h3 ⟨j, hj, h⟩ hlt⟩
    · left
      rw [hy j hj]
      exact h.elim id fun h => (h1 j hj h).1
    · exact absurd ((hw j₀ j1).elim id fun h => (h1 j₀ j1 h).1) j2
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, V, h1, h2, h3⟩ | K | ⟨hSnd, hSd⟩
  · exact (C.no_home hW hb.1 pb.2 hB.xl.2 (dpa hb pb) h0 h1 h2 h3).elim
  · -- the leader breaks
    have hB' := hB.brk hb.1 hy K
    have low : ∀ {j}, j ≠ l ∧ j ≠ a → Dn col x y v j → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (y' l).2 := fun {j} hj hd hlt => by
      have p := (I.dp ⟨j, hj, .inl hd⟩ hlt).1
      have : ¬ (y' l).2 < (x l).2 := fun h => by
        have h1 := K.dn hlt h j hj.1
        have h3 := hd.2
        rw [row_eq] at h3
        linarith [rr_one col j]
      linarith [not_lt.1 this]
    by_cases hcu : ∃ g, g ≠ l ∧ Cu col x y l v g
    · right
      obtain ⟨g, gl, hg⟩ := hcu
      obtain rfl := hc g gl hg
      obtain ⟨-, k, k1, k2, k3, -⟩ := hg
      obtain ⟨c1, c2, c3, c4, -⟩ := C.facts gl k1 k2 k3
      refine ⟨g, b, d, hB', gl, hb.1, hd.1, bc, dc, bd, ⟨by rw [hy b hb.1]; exact pb.1, pb.2⟩, ⟨by rw [hy d hd.1]; exact pd.1, pd.2⟩, c4, ?_, c1.ge, ?_,
        fun _ => ⟨k, k1, k2, k3⟩, fun h hlt => ⟨c3.le, ?_⟩⟩
      · refine (K.out c4).mono fun j ⟨hj, _⟩ => ⟨?_, rfl⟩
        rcases hj with rfl | rfl
        · exact hb.1
        · exact hd.1
      · exact not_le.1 fun h => hz (rad_eq (K.out c4) c2 c1 h)
      · rcases h with h | h
        · exact low hb (dn' hb.1 h) hlt
        · exact low hd (dn' hd.1 h) hlt
    · left
      refine build (fun j hj h => absurd ⟨j, hj, h⟩ hcu) hB' (fun ⟨j, hj, h⟩ => low hj h) ?_
      by_cases h0 : (x l).1 = 0
      · exact .inr (.inr ⟨h0, K.mid h0⟩)
      · exact .inl ⟨h0, (K.out h0).mono fun j ⟨hj, _⟩ => ⟨hj.1, rfl⟩⟩
  · -- the leader acts in a good view
    left
    obtain ⟨hgd, hSd⟩ := hSd.resolve_left hz
    by_cases h0 : (x l).1 = 0
    · have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
      have hG' := fun j h1 h3 => (I.gd C h0 (j := j) h1 h3).2
      have ha := (hB.fo a I.al).2.2
      rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩
      · exact (no_pattern C (I.kin C) I.al hG' ha (I.high C hS h0) hP).elim
      obtain rfl := same_level C.hn (I.kin C) I.al hG' ha (I.high C hS h0) hG
      have nc : ∀ j, j ≠ l → Cu col x y l Ξ j → Dn col x y Ξ j := fun j hj h => absurd h (no_cu C h0 hj)
      rcases h with ⟨-, h1, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
      · obtain ⟨-, r1, r2, r3⟩ := C.ray hf b0 b1 h3
        refine build nc (hB.near hy hlt (by linarith) (by rw [h0, zero_mul]) ⟨by linarith, r2⟩) (fun _ _ => r1)
          (.inr (.inl ⟨f, hf, 0, β, le_rfl, zero_le_one, b0, b1, ?_, h3, fun h => absurd h zero_ne_one⟩))
        rw [onWay_zero]; exact Prod.ext h0 h1
      · exact absurd h0 h1
      · have e1 : (y' l).1 = 0 := by rw [h1]; show (x l).1 + β * (0 - (x l).1) = 0; rw [h0]; ring
        have e2 : (y' l).2 = (x l).2 + β * (Ξ - (x l).2) := by rw [h1]; rfl
        have hv := hB.xl
        have e3 : (x l).2 ≤ (y' l).2 := by rw [e2]; nlinarith
        refine build nc (hB.near hy hlt (by rw [e1, abs_zero]; norm_num) (by rw [h0, zero_mul])
          ⟨hv.1.trans e3, by rw [e2]; nlinarith⟩) (fun ⟨j, hj, h⟩ hlt => (I.dp ⟨j, hj, .inl h⟩ hlt).1.trans e3) (.inr (.inr ⟨h0, .inl e1⟩))
    · obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hSnd
      obtain ⟨rfl, q, hq, t, t0, t1, ht⟩ := C.srv_lev hb.1 hd.1 bd pb.2 pd.2 hSr hB.xl.2 fun h => h.elim (dpa hb pb) (dpa hd pd)
      have hg := hgd Ξ h0 hSr
      obtain ⟨r0, -, -, r3⟩ := C.ray hq t0 t1 ht
      -- the new target is on a ray
      obtain ⟨q, hq, t, t', t0, t1, t0', t1', ht, ht', hrow⟩ : ∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧
          x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t ∧ y' l = onWay 0 Ξ (signalFor col x 0 Ξ q) t' ∧ (t = 1 → (x q).2 = rowOf col Ξ q) := by
        have home : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, Ξ) β →
            ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ y' l = onWay 0 Ξ (signalFor col x 0 Ξ q) t' := fun {β} b0 b1 h =>
          ⟨t + β * (0 - t), by nlinarith, by nlinarith, by rw [h, ← way_ray, ← ht, onWay_zero]⟩
        rcases hSd with ⟨M, hP, h⟩ | ⟨Ξ', hG, β, b0, b1, h⟩
        · obtain ⟨β, b0, b1, h⟩ := h h0
          obtain ⟨e1, e2⟩ := SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hg
          rw [← e1] at h
          obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h
          exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun _ => e2 q hq⟩
        obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
        obtain rfl := gd_two (hg p hp) (hg p' hp') (hG p hp) (hG p' hp') hne
        rcases h with ⟨h1, -⟩ | ⟨-, f, hf, s, s0, h1, h3⟩ | ⟨h1, h3⟩
        · exact absurd h1 h0
        · have s1 : s ≤ 1 := by
            have c1 := (C.facts (p := signalFor col x 0 Ξ' f) (Ξ := Ξ') hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl).1
            have c2 : rad Ξ' (x l) = s ^ 2 * rad Ξ' (signalFor col x 0 Ξ' f) := by
              rw [h1]; unfold rad onWay; simp only; ring
            rw [r0, c1] at c2
            nlinarith
          have e : y' l = onWay 0 Ξ' (signalFor col x 0 Ξ' f) (s + β * (1 - s)) := by rw [h3, ← way_ray, ← h1, onWay_one]
          refine ⟨f, hf, s, s + β * (1 - s), s0.le, s1, by nlinarith, by nlinarith, h1, e, fun hs => absurd ?_ hz⟩
          rw [e, h1, hs]; congr 1; ring
        · obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h3
          exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun h => h1 q hq h0 (by rw [ht, h, onWay_one])⟩
      obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
      obtain ⟨-, r1', r2', r3'⟩ := C.ray hq t0' t1' ht'
      have done : ∀ j, j ≠ l → Cu col x y l Ξ j → Dn col x y Ξ j := fun j hj ⟨_, k, k1, k2, k3, k4⟩ => by
        have e := (C.ray hq t0 t1 ht).1
        rw [(C.facts hj k1 k2 k3).1] at e
        have h1 : t = 1 := by nlinarith
        have hr := hrow h1
        rw [h1, onWay_one] at ht
        obtain ⟨rfl, rfl⟩ := C.dec hj hq k1 k2 (rk_pos (mem_palette col q)) (rk_le _ _) k3 ht
        exact ⟨Prod.ext (C.yx hj) (le_antisymm (hB.fo j hj).2.1 (by rw [hr]; exact k4)), hr⟩
      have hside : 0 ≤ (x l).1 * (y' l).1 := by
        rw [ht, ht']; unfold onWay; simp only
        have : (0 + t * ((signalFor col x 0 Ξ q).1 - 0)) * (0 + t' * ((signalFor col x 0 Ξ q).1 - 0)) = t * t' * (signalFor col x 0 Ξ q).1 ^ 2 := by
          ring
        rw [this]; positivity
      refine build done (hB.near hy (by linarith) (by linarith) hside ⟨by linarith, r2'⟩) (fun _ _ => r1')
        (.inr (.inl ⟨q, hq, t, t', t0, t1, t0', t1', ht, ht', fun h => .inr ?_⟩))
      have hr := hrow h
      by_cases hqa : q = a
      · exact .inr ⟨hqa, by rw [← hqa]; exact hr.le⟩
      · refine .inl ⟨hqa, dn hq ?_⟩
        rcases I.an q hq hqa with h' | h'
        · exact ⟨h'.1, hr⟩
        · exact done q hq h'

end Pe
/-! ## The final phase, if all others have one colour -/

/-- **One *Look* of the leader on the middle column, with heights.**  It stays on its height; or goes down; or reads a pattern `M` and goes to `M + 1/2` or
to the row of a follower that is exactly `1/4` below; or it is in a service, and then either its height is a level of all followers or all are within
`1/4` of their rows. -/
theorem mid_look (C : Fix col x y e l) (h0 : (x l).1 = 0) (hL : Look col x l z) :
    z.2 = (x l).2 ∨ (z.1 = 0 ∧ z.2 < (x l).2 ∧ ∀ j, j ≠ l → (x l).2 - 3 / 4 ≤ (x j).2) ∨
      (z.1 = 0 ∧ ∃ M, Pat col x (fun j => j ≠ l) M ∧ ∃ β T, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x l).2 + β * (T - (x l).2) ∧
        (T = M + 1 / 2 ∨ T = (x l).2 ∨ ∃ j, j ≠ l ∧ (x j).2 = M - rr col j - 1 / 4 ∧ T = M - rr col j)) ∨
      (∃ Ξ, (∀ j, j ≠ l → Gd col x Ξ j) ∧ ∃ j, j ≠ l ∧ (x j).2 ≠ rowOf col Ξ j) ∧
        ∃ Ξ, ((x l).2 = Ξ ∧ ∀ j, j ≠ l → Gd col x Ξ j) ∨ ∀ j, j ≠ l → |(x j).2 - rowOf col Ξ j| ≤ 1 / 4 := by
  have ho := C.ho
  have hn := C.hn
  have hc := C.hc
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have onc : ∀ {j}, j ≠ l → OnCol n (x j).1 := fun hj => C.onc hj
  have e1 : (partWay (x l) (t.1, t.2 + (x l).2) β).1 = β * t.1 := by unfold partWay; simp only; rw [h0]; ring
  have e2 : (partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 + β * t.2 := by unfold partWay; simp only; ring
  rw [e1, e2]
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW⟩, -⟩ | ⟨-, hs⟩⟩
  · exfalso
    obtain ⟨b, j, hj, hne⟩ := ((SevenSpan.home_iff hA).1 hH).2.2
    obtain ⟨rfl, rfl⟩ := C.ld hj
    exact hne h0
  · exfalso
    have := (((SevenSpan.wait_iff hA).1 hW).1 0 l hl).1
    rw [SevenSpanOdd.offs_mid, h0, abs_zero] at this
    norm_num at this
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨⟨c, -, hS⟩, hT⟩ | ⟨-, w, ⟨-, hmin⟩, hB⟩
  · have hO : ¬ Outside 0 (x l).1 := by unfold Outside; rw [ite_eq_left rfl, h0, abs_zero]; norm_num
    obtain ⟨-, Ξ₀, hS⟩ := hS
    have hgood : InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ₀ ∨
        ((0 : ℝ) = Ξ₀ ∧ ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ₀ q) := by
      rcases hS with ⟨-, hg, hR⟩ | h
      · refine .inr ⟨?_, fun q hq hf => (hg q (Finset.mem_insert_of_mem hq) hf).resolve_right ?_⟩
        · rcases hR 0 hb0 _ (Finset.mem_insert_self _ _) hl.2 with h | ⟨q, hq, hf, -, ⟨s, -, -, s1, s2⟩, -⟩
          · exact congrArg Prod.snd h
          · rcases Finset.mem_insert.1 hq with rfl | hq
            · exact absurd hl.2 (hf 0 hb0 ∘ fun h => by simp only at h ⊢; rw [h0]; unfold Near; norm_num)
            · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
              have hne := (sig_facts ho (onc hj) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le (palette col) _) Ξ₀).2.2.2.1
              have s1 : (x l).1 - 0 = s * ((sig n (palette col).card 0 Ξ₀ (x j).1 (rk (palette col) (col j))).1 - 0) := s1
              have s2 : (0 : ℝ) - Ξ₀ = s * _ := s2
              rw [h0, sub_zero, sub_zero] at s1
              have s0 : s = 0 := (mul_eq_zero.1 s1.symm).resolve_right hne
              rw [s0, zero_mul] at s2; linarith
        · rintro ⟨b, hb, -, -, q', hq', hw, e'⟩
          obtain rfl := (base_odd ho).1 hb
          obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
          rcases Finset.mem_insert.1 hq' with rfl | hq'
          · exact (sig_facts ho (onc hj) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ₀).2.2.2.1
              ((congrArg Prod.fst e').symm.trans h0)
          · obtain ⟨g, hg, rfl⟩ := (hQ q').1 hq'
            exact inn hg 0 hb0 hw
      · exact .inl h
    rcases SevenSpanMid.sound_step ho hn hc hl hQ hO ⟨Ξ₀, hgood.imp_right And.right⟩ hT with ht | ⟨Ξ, hP, ht⟩ | ⟨Ξ, hSv, -⟩
    · left; rw [ht]; ring
    · right; right; left
      have hPt := SevenSpanMid.pat_of ho (F := fun j => j ≠ l) (v := (x l).2) (fun j hj => hQ.mem hj) (fun j hj => (inn hj).foll) hP
      rcases ht with ⟨-, ht⟩ | ⟨-, ⟨-, k, ⟨q, hq, hf, hk, hcl⟩, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩
      · exact ⟨by rw [ht]; ring, _, hPt, β, Ξ + (x l).2, b0, b1, by rw [ht]; ring, .inl (by ring)⟩
      · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        have h3 : off (palette col) Ξ (lower (x l).2 x j, col j) = -(1 / 4) := by
          rcases hcl with h | h
          · exact h.2
          · exact absurd (own_mid _) h.1
        have h4 : (x j).2 - (x l).2 - row Ξ (rk (palette col) (col j)) = -(1 / 4) := h3
        have hk : rr col j = k := hk
        unfold row at h4
        refine ⟨by rw [ht]; ring, _, hPt, β, row Ξ k + (x l).2, b0, b1, by rw [ht]; ring, .inr (.inr ⟨j, hj, ?_, ?_⟩)⟩
        · linarith
        · rw [hk]; unfold row; ring
      · exact ⟨by rw [ht]; ring, _, hPt, β, Ξ + (x l).2, b0, b1, by rw [ht]; ring, .inl (by ring)⟩
      · exact ⟨by rw [ht, h0]; ring, _, hPt, β, (x l).2, b0, b1, by rw [ht]; ring, .inr (.inl rfl)⟩
    · right; right; right
      refine ⟨⟨_, SevenSpanMid.serves ho hn hc hl hQ hSv⟩, Ξ₀ + (x l).2, ?_⟩
      rcases hgood with h | ⟨h, hg⟩
      · right
        intro j hj
        have h3 := (h.1 _ (Finset.mem_insert_of_mem (hQ.mem hj)) (inn hj).foll).1
        have h3 : |(x j).2 - (x l).2 - row Ξ₀ (rk (palette col) (col j))| ≤ 1 / 4 := h3
        have e3 : (x j).2 - rowOf col (Ξ₀ + (x l).2) j = (x j).2 - (x l).2 - row Ξ₀ (rk (palette col) (col j)) := by unfold rowOf row; ring
        rw [e3]; exact h3
      · left
        exact ⟨by rw [← h]; ring, fun j hj => SevenSpanMid.gd_of (hg _ (hQ.mem hj) (inn hj).foll)⟩
  · -- the break
    have hw : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hmin _ (inner_tidy (hQ.mem hj) (inn hj)) (inn hj).foll
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    unfold BreakAt at hB
    rw [SevenSpanOdd.offs_mid, h0, abs_zero] at hB
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨hd, ⟨-, ht⟩ | ⟨hnd, ht⟩⟩⟩
    · norm_num at h
    · left; rw [ht]; ring
    · left; rw [ht]; ring
    · rw [not_le] at hd
      rw [ht]
      rcases b0.eq_or_lt with hb | hb
      · left; rw [← hb]; ring
      right; left
      refine ⟨by ring, by nlinarith, fun j hj => ?_⟩
      have : ¬ w + 3 / 4 < 0 := fun h => hnd ⟨by norm_num, h⟩
      linarith [hw j hj]

/-- **All others rest on the lowest row and the wrong call goes on.**  All of them have the highest rank; `a` is not above its right row and its target is
more than `1/4` below it.  While the leader is less than `2/5` from the middle it is not below the right row of `a`. -/
structure Se (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop where
  ba : SevenOddHeld.Base col x y l v
  al : a ≠ l
  hi : ∀ j, j ≠ l → j ≠ a → rr col j = (palette col).card
  wr : (y a).2 < rowOf col v a - 1 / 4
  lo : (x a).2 ≤ rowOf col v a
  dn : ∀ j, j ≠ l → j ≠ a → Dn col x y v j
  hh : |(x l).1| < 2 / 5 → rowOf col v a ≤ (x l).2 ∧ rowOf col v a ≤ (y l).2
  ld : ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun j => j ≠ l ∧ j ≠ a) x) ∨
    (∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t ∧
      y l = onWay 0 v (signalFor col x 0 v q) t') ∨
    ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2))

theorem Pe.served (I : Pe col x y l v a θ) (hθ : 1 / 4 ≤ θ) (hi : ∀ j, j ≠ l → j ≠ a → rr col j = (palette col).card)
    (hn : 5 ≤ n) (hS : Served col x y l v a) : Se col x y l v a := by
  obtain ⟨h0, hd, ha⟩ := hS
  obtain ⟨b, b1, b2, -⟩ := fourth hn l a a
  refine ⟨I.ba, I.al, hi, by linarith [I.wr], ha, hd, fun hlt => ?_, ?_⟩
  · obtain ⟨h1, h3⟩ := I.dp ⟨b, ⟨b1, b2⟩, .inl (hd b b1 b2)⟩ hlt
    rw [row_eq]
    have := rr_one col a
    constructor <;> linarith
  · rcases I.ld with ⟨h, -⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', h1, h3, -⟩ | h
    · exact absurd h0 h
    · exact .inr (.inl ⟨q, hq, t, t', t0, t1, t0', t1', h1, h3⟩)
    · exact .inr (.inr h)

namespace Se

variable (I : Se col x y l v a) (C : Fix col x y e l)
include I

theorem lt : ((rr col a : ℕ) : ℝ) + 1 ≤ (palette col).card := by
  have h1 := (I.ba.fo a I.al).1
  have h3 := I.wr
  rw [row_eq] at h3
  have : ((rr col a : ℕ) : ℝ) < (palette col).card := by linarith
  have : rr col a < (palette col).card := by exact_mod_cast this
  exact_mod_cast this

theorem at_low (h1 : j ≠ l) (h3 : j ≠ a) : (x j).2 = v - (palette col).card - 1 / 2 := by
  rw [(I.dn j h1 h3).2, row_eq, I.hi j h1 h3]

/-- A level that is good for one of the others and not below the leader is `v`. -/
theorem level (hlt : |(x l).1| < 2 / 5) (h1 : j ≠ l) (h3 : j ≠ a) (hg : Gd col x Ξ j) (hΞ : (x l).2 ≤ Ξ) : Ξ = v := by
  have h := I.at_low h1 h3
  rcases hg with hg | hg
  · have := (I.hh hlt).1
    rw [row_eq] at this
    linarith [I.lt]
  · rw [hg, row_eq, I.hi j h1 h3] at h; linarith

include C

theorem mate : rr col l = rr col a := by
  obtain ⟨j, j1, j2⟩ := C.tw a
  have ej : rr col j = rr col a := by unfold rr; rw [j2]
  by_cases h : j = l
  · rw [← h]; exact ej
  · have h1 := I.lt
    rw [← ej, I.hi j h j1] at h1; linarith

/-- There are only two ranks. -/
theorem ranks (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) : k = rr col a ∨ k = (palette col).card := by
  obtain ⟨c, hc, hk⟩ := SevenManyLooks.rk_onto (palette col) k1 k2
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hc
  have hk : rr col g = k := hk
  by_cases h1 : g = l
  · left; rw [← hk, h1]; exact I.mate C
  by_cases h3 : g = a
  · left; rw [← hk, h3]
  · right; rw [← hk]; exact I.hi g h1 h3

/-- **No last signal**, `Se`. -/
theorem no_last (hi : i ≠ l) (hyi : y i = x i) (h : LastSig col x l i z M k) : z = x i := by
  have P : ∀ j, j ≠ l → j ≠ i → M - rr col j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ M - rr col j := fun j h1 h3 => h.pat.1 j ⟨h1, h3⟩
  obtain ⟨o1, o2⟩ := h.own
  have hlt := I.lt
  have hM : M = v - 1 / 2 := by
    obtain ⟨g, g1, g2, g3⟩ := h.pat.exact C.ho C.hn C.hc C.hl hi
    by_cases hga : g = a
    · obtain ⟨b, b1, b2, b3⟩ := fourth C.hn l a i
      have h1 := (P b b1 b3).2
      rw [I.at_low b1 b2, I.hi b b1 b2] at h1
      have h3 := I.lo
      rw [← hga, g3, row_eq] at h3
      linarith
    · rw [I.at_low g1 hga, I.hi g g1 hga] at g3; linarith
  have hk : k = (palette col).card := by
    by_cases hia : i = a
    · refine (I.ranks C h.k1 h.k2).resolve_left fun h' => ?_
      have h3 := I.wr
      rw [← hia, hyi, row_eq] at h3
      rw [h', ← hia] at o1; linarith
    · rw [I.at_low hi hia] at o1 o2
      exact nat_near (by linarith) (by linarith)
  have hx : M - k ≤ (x i).2 := by
    have := (I.ba.fo i hi).1
    rw [hyi] at this
    rw [hM, hk]; linarith
  refine Prod.ext h.side (le_antisymm (h.new.2.trans hx) (not_lt.1 fun hz => ?_))
  have h1 := (h.down hz).1
  rw [I.mate C, hk] at h1
  rw [← h1] at hlt; linarith

theorem lt25 (h : Mv x y x') (hlt : |(x' l).1| < 2 / 5) : |(x l).1| < 2 / 5 := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  rcases I.ld with ⟨-, h1⟩ | ⟨q, hq, t, t', t0, t1, -, -, h1, -⟩ | ⟨h1, -⟩
  · rw [hβ] at hlt; exact ((h1.way b0 b1).1 hlt).1
  · linarith [(C.ray hq t0 t1 h1).2.2.2]
  · rw [h1, abs_zero]; norm_num

/-- **A move keeps `Se`.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Se col x' y l v a ∧ Keep col x y x' y l v := by
  have cu : ∀ {j}, j ≠ l → Cu col x y l v j → Cu col x' y l v j := fun {j} hj ⟨h1, k, k1, k2, k3, k4⟩ => by
    have hx := h.fix h1
    exact ⟨by rw [hx]; exact h1, k, k1, k2, by rw [hx, C.same C' hj]; exact k3, k4⟩
  have fx : ∀ j, j ≠ l → j ≠ a → x' j = x j := fun j h1 h3 => h.fix (I.dn j h1 h3).1
  have hs : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun {q} hq => by unfold signalFor; rw [C.same C' hq]
  refine ⟨⟨I.ba.move h, I.al, I.hi, I.wr, h.le I.lo (by linarith [I.wr]), fun j h1 h3 => ?_, fun hlt => ?_, ?_⟩, fun j hj hd => ?_, fun hyl _ => ?_⟩
  · unfold Dn; rw [fx j h1 h3]; exact I.dn j h1 h3
  · obtain ⟨p1, p2⟩ := I.hh (I.lt25 C h hlt)
    exact ⟨h.ge p1 p2, p2⟩
  · obtain ⟨β, b0, b1, hβ⟩ := h l
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
    rcases I.ld with ⟨h0, h1⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', h1, h3⟩ | ⟨h0, h1⟩
    · left
      have hm := h1.move b0 b1
      rw [← hβ] at hm
      refine ⟨fun h' => ?_, hm.mono fun j hj => ⟨hj, fx j hj.1 hj.2⟩⟩
      have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
    · refine .inr (.inl ⟨q, hq, t + β * (t' - t), t', ?_, ?_, t0', t1', ?_, ?_⟩)
      · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
      · rw [hs hq, hβ, ← way_ray, ← h1, ← h3]
      · rw [hs hq]; exact h3
    · by_cases h0' : (x' l).1 = 0
      · refine .inr (.inr ⟨h0', h1.imp_right fun h1 => ?_⟩)
        rw [hβ]; show _ = (x l).2 + β * ((y l).2 - (x l).2); rw [h1]; ring
      · left
        have h1 : (y l).2 = (x l).2 := h1.resolve_left fun h1 => h0' (by rw [e1, h0, h1]; ring)
        exact ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 h1 (by rw [← hβ]; exact h0')⟩
  · rcases hd with hd | hd
    · exact .inl (by rw [h.fix hd]; exact hd)
    · exact .inr (cu hj hd)
  · have hx := h.fix hyl
    exact ⟨by rw [hx]; exact hyl, hx, fun j hj hd => cu hj hd⟩

omit C in
theorem same_state (hy : y' = y) : Se col x y' l v a ∧ Keep col x y x y' l v := by
  subst hy; exact ⟨I, fun _ _ h => h, fun h _ => ⟨h, rfl, fun _ _ h => h⟩⟩

omit C in
/-- The leader does not go down beside the middle column. -/
theorem not_down (hn : 5 ≤ n) (hlt : |(x l).1| < 2 / 5) (h : z.2 < (x l).2 → ∀ j, j ≠ l → j ≠ a → (x l).2 - 3 / 4 ≤ (x j).2) : (x l).2 ≤ z.2 := by
  by_contra hz
  obtain ⟨b, b1, b2, -⟩ := fourth hn l a a
  have h1 := h (not_le.1 hz) b b1 b2
  have h3 := (I.hh hlt).1
  rw [I.at_low b1 b2] at h1
  rw [row_eq] at h3
  linarith [I.lt]

/-- **A follower looks**, `Se`: only `a` can get a new target, a lower one. -/
theorem foll_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    (Se col x y' l v a ∧ Keep col x y x y' l v) ∨ ∃ g b d, Ex col x y' l v g b d := by
  have hyl : y' l = y l := hy l hi.symm
  have still : y' i = x i → (Se col x y' l v a ∧ Keep col x y x y' l v) := fun h => I.same_state (funext fun j => by
    by_cases hj : j = i
    · rw [hj, h, hyi]
    · exact hy j hj)
  by_cases h0 : (x l).1 = 0
  · left
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, h⟩
    · exact still h
    · exact still (I.no_last C hi hyi h)
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (still h)
  obtain ⟨c1, c2, c3, -, c5⟩ := C.facts hi k1 k2 k3
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨b, b1, b2, b3⟩ := fourth C.hn l a i
  obtain rfl := I.level hlt b1 b2 (hG b b1 b3) c2.le
  have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  by_cases hia : i = a
  swap
  · refine .inl (still (Prod.ext z1 (le_antisymm z3 ?_)))
    rw [I.at_low hi hia]; unfold row at z2; linarith
  subst hia
  obtain ⟨d, d1, d2, -, d4⟩ := fifth C.hn l i i b
  have hB : SevenOddHeld.Base col x y' l Ξ := I.ba.follow hi hy (by unfold row at z2; linarith) z3
  have dn : ∀ j, j ≠ l → j ≠ i → Dn col x y' Ξ j := fun j h1 h3 => ⟨by rw [hy j h3]; exact (I.dn j h1 h3).1, (I.dn j h1 h3).2⟩
  have hwr := I.wr
  rw [hyi] at hwr
  by_cases hr : y l = x l
  · left
    have ci : Cu col x y' l Ξ i := ⟨hyl.trans hr, k, k1, k2, k3, z2⟩
    have cu : ∀ {j}, j ≠ l → Cu col x y l Ξ j → Cu col x y' l Ξ j := fun {j} hj ⟨h1, k', k1', k2', k3', k4'⟩ => by
      obtain ⟨rfl, -⟩ := C.dec hj hi k1' k2' k1 k2 k3' k3
      exact ci
    refine ⟨⟨hB, hi, I.hi, z3.trans_lt hwr, I.lo, dn, by rw [hyl]; exact I.hh, by rw [hyl]; exact I.ld⟩,
      fun j hj h => ?_, fun _ _ => ⟨hyl.trans hr, rfl, fun j hj h => cu hj h⟩⟩
    by_cases h' : j = i
    · rw [h']; exact .inr ci
    · exact h.imp (fun h => by rw [hy j h']; exact h) (cu hj)
  · right
    rcases I.ld with ⟨-, h1⟩ | ⟨q, hq, t, t', t0, t1, -, -, h1, -⟩ | ⟨h1, -⟩
    · have hge := I.not_down C.hn hlt (z := y l) fun hz j j1 j2 => (h1.near hlt).2.2 hz j ⟨j1, j2⟩
      refine ⟨i, b, d, hB, hi, b1, d1, b2, d2, d4.symm, ⟨(dn b b1 b2).1, .inr (dn b b1 b2).2⟩, ⟨(dn d d1 d2).1, .inr (dn d d1 d2).2⟩, h0, ?_, c1.ge, ?_,
        fun _ => ⟨k, k1, k2, k3⟩, fun _ _ => ⟨c3.le, ?_⟩⟩
      · rw [hyl]
        refine h1.mono fun j ⟨hj, _⟩ => ⟨?_, rfl⟩
        rcases hj with rfl | rfl
        · exact ⟨b1, b2⟩
        · exact ⟨d1, d2⟩
      · rw [hyl]; exact not_le.1 fun h => hr (rad_eq h1 c2 c1 h)
      · rw [hyl]; linarith
    · exfalso
      have e := (C.ray hq t0 t1 h1).1
      rw [c1] at e
      have ht : t = 1 := by nlinarith
      rw [ht, onWay_one] at h1
      obtain ⟨rfl, rfl⟩ := C.dec hq hi (rk_pos (mem_palette col q)) (rk_le _ _) k1 k2 h1 k3
      have h7 : rowOf col Ξ q ≤ (x q).2 := r1
      linarith
    · exact absurd h1 h0

/-- **The leader looks**, `Se`. -/
theorem lead_look (hrest : y ≠ x) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    (Se col x y' l v a ∧ Keep col x y x y' l v) ∨ ∃ g b d, Ex col x y' l v g b d := by
  have hB := I.ba
  have hlow := I.lt
  have k0 : (1 : ℝ) ≤ rr col a := rr_one col a
  by_cases hz : y' l = x l
  · refine .inl (I.same_state (funext fun j => ?_))
    by_cases hj : j = l
    · rw [hj, hz, hyl]
    · exact hy j hj
  have hya : y a ≠ x a := fun h => hrest (funext fun j => by
    by_cases h1 : j = l
    · rw [h1]; exact hyl
    by_cases h3 : j = a
    · rw [h3]; exact h
    · exact (I.dn j h1 h3).1)
  have hrow := row_eq col v a
  -- the new state, if `a` is not called
  have build : ¬ Cu col x y l v a → SevenOddHeld.Base col x y' l v → (|(x l).1| < 2 / 5 → rowOf col v a ≤ (y' l).2) →
      (((x l).1 ≠ 0 ∧ Out (x l) (y' l) (fun j => j ≠ l ∧ j ≠ a) x) ∨
        (∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t ∧
          y' l = onWay 0 v (signalFor col x 0 v q) t') ∨
        ((x l).1 = 0 ∧ ((y' l).1 = 0 ∨ (y' l).2 = (x l).2))) → Se col x y' l v a ∧ Keep col x y x y' l v := fun h1 h2 h3 h4 => by
    refine ⟨⟨h2, I.al, I.hi, by rw [hy a I.al]; exact I.wr, I.lo, fun j j1 j2 => ⟨by rw [hy j j1]; exact (I.dn j j1 j2).1, (I.dn j j1 j2).2⟩,
      fun hlt => ⟨(I.hh hlt).1, h3 hlt⟩, h4⟩, fun j hj h => .inl ?_, fun _ hw => ?_⟩
    · rw [hy j hj]
      by_cases hja : j = a
      · subst hja; exact h.resolve_right h1
      · exact (I.dn j hj hja).1
    · exact absurd (hw a I.al) (not_or.2 ⟨hya, h1⟩)
  obtain ⟨b, b1, b2, -⟩ := fourth C.hn l a a
  have hb := I.at_low b1 b2
  by_cases h0 : (x l).1 = 0
  · left
    have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
    obtain ⟨hh, -⟩ := I.hh hlt
    have nc := Pe.no_cu (v := v) C h0 I.al
    have flat : (y' l).2 = (x l).2 → Se col x y' l v a ∧ Keep col x y x y' l v := fun h => by
      refine build nc ⟨fun j hj => by rw [hy j hj]; exact hB.fo j hj, hB.xl, by rw [h]; exact hB.xl, by rw [h0, zero_mul],
        fun h' => absurd h' (not_le.2 hlt), fun _ => .inr (.inl ⟨h, b, b1, by linarith⟩)⟩ (fun _ => by rw [h]; exact hh) (.inr (.inr ⟨h0, .inr h⟩))
    have hL : Look col x l (y' l) := by
      obtain ⟨Q, σ, β, s, -, h1, h3, h4, h5, h6, -⟩ := hT
      exact ⟨Q, σ, β, s, h1, h3, h4, h5, h6⟩
    rcases mid_look C h0 hL with h | ⟨-, h1, h3⟩ | ⟨h1, M, hP, β, T, β0, β1, h3, h4⟩ | ⟨⟨Ξ, h1, h3⟩, Ξ', h4⟩
    · exact flat h
    · exact absurd (I.not_down C.hn hlt fun _ j j1 _ => h3 j j1) (not_le.2 h1)
    · -- the final phase
      obtain rfl := pat_level C I.al (fun j j1 j2 => (I.dn j j1 j2).2) (hP.mono fun j hj => hj.1)
      have hxv := hB.xl.2
      have T1 : rowOf col v a ≤ T ∧ T ≤ v := by
        rcases h4 with h | h | ⟨j, j1, j2, h⟩
        · rw [h]; constructor <;> linarith
        · rw [h]; exact ⟨hh, hxv⟩
        · by_cases hja : j = a
          · rw [h, hja]; constructor <;> linarith
          · exfalso
            rw [I.at_low j1 hja, I.hi j j1 hja] at j2; linarith
      have g1 : rowOf col v a ≤ (y' l).2 := by rw [h3]; nlinarith [mul_nonneg β0 (sub_nonneg.2 T1.1), mul_nonneg (sub_nonneg.2 β1) (sub_nonneg.2 hh)]
      have g2 : (y' l).2 ≤ v := by rw [h3]; nlinarith [mul_nonneg β0 (sub_nonneg.2 T1.2), mul_nonneg (sub_nonneg.2 β1) (sub_nonneg.2 hxv)]
      exact build nc (hB.near hy hlt (by rw [h1, abs_zero]; norm_num) (by rw [h0, zero_mul]) ⟨by linarith, g2⟩) (fun _ => g1)
        (.inr (.inr ⟨h0, .inl h1⟩))
    · -- no service under a lower level
      exfalso
      have ha := (hB.fo a I.al).1.trans (hB.fo a I.al).2.1
      have hlo := I.lo
      have ea : (x a).2 = v - (palette col).card - 1 / 2 := by
        have hga := h1 a I.al
        have hgb := h1 b b1
        simp only [Gd, row_eq] at hga hgb
        rw [I.hi b b1 b2, hb] at hgb
        rcases hgb with h | h
        · rcases hga with h' | h' <;> linarith
        · exfalso
          obtain rfl : Ξ = v := by linarith
          obtain ⟨j, j1, j2⟩ := h3
          by_cases hja : j = a
          · subst hja
            rcases hga with h' | h'
            · linarith
            · exact j2 (by rw [row_eq]; exact h')
          · exact j2 (I.dn j j1 hja).2
      rcases h4 with ⟨h, h4⟩ | h4
      · obtain rfl := I.level hlt b1 b2 (h4 b b1) h.le
        rcases h4 a I.al with h' | h' <;> linarith
      · have p1 := abs_le.1 (h4 a I.al)
        have p2 := abs_le.1 (h4 b b1)
        rw [row_eq] at p1 p2
        rw [I.hi b b1 b2] at p2
        linarith [p1.1, p1.2, p2.1, p2.2]
  -- beside the middle column
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K | ⟨hSnd, hSd⟩
  · exfalso
    have hV := h1 b b1
    rcases h2.lt_or_eq with h | h
    · have := (I.hh h).1; linarith
    · refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [SevenSpanOdd.offs_mid]; exact h, rfl⟩
      · rw [h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), h3, h]; linarith
  · -- the leader breaks
    have hB' := hB.brk b1 hy K
    have hge := fun hlt => I.not_down C.hn hlt (z := y' l) fun hz j j1 _ => K.dn hlt hz j j1
    by_cases hg : Cu col x y l v a
    · right
      obtain ⟨-, k, k1, k2, k3, -⟩ := hg
      obtain ⟨c1, c2, c3, c4, -⟩ := C.facts I.al k1 k2 k3
      obtain ⟨d, d1, d2, -, d4⟩ := fifth C.hn l a a b
      have pin : ∀ j, j ≠ l → j ≠ a → Pin col x y' v j := fun j j1 j2 => ⟨by rw [hy j j1]; exact (I.dn j j1 j2).1, .inr (I.dn j j1 j2).2⟩
      refine ⟨a, b, d, hB', I.al, b1, d1, b2, d2, d4.symm, pin b b1 b2, pin d d1 d2, c4, ?_, c1.ge, ?_, fun _ => ⟨k, k1, k2, k3⟩,
        fun _ hlt => ⟨c3.le, by linarith [hge hlt]⟩⟩
      · refine (K.out c4).mono fun j ⟨hj, _⟩ => ⟨?_, rfl⟩
        rcases hj with rfl | rfl
        · exact b1
        · exact d1
      · exact not_le.1 fun h => hz (rad_eq (K.out c4) c2 c1 h)
    · exact .inl (build hg hB' (fun hlt => (I.hh hlt).1.trans (hge hlt)) (.inl ⟨h0, (K.out h0).mono fun j hj => ⟨hj.1, rfl⟩⟩))
  · -- the leader acts in a good view: `a` is on its right row
    left
    obtain ⟨hgd, hSd⟩ := hSd.resolve_left hz
    obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hSnd
    have hg := hgd Ξ h0 hSr
    obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := hSr
    obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
    have hlt : |(x l).1| < 2 / 5 := by linarith
    obtain rfl := I.level hlt b1 b2 (hg b b1) r2
    obtain ⟨q, hq, t, t', t0, t1, t0', t1', ht, ht'⟩ : ∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧
        x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t ∧ y' l = onWay 0 Ξ (signalFor col x 0 Ξ q) t' := by
      have home : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, Ξ) β →
          ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ y' l = onWay 0 Ξ (signalFor col x 0 Ξ q) t' := fun {β} b0 b1 h =>
        ⟨t + β * (0 - t), by nlinarith, by nlinarith, by rw [h, ← way_ray, ← ht, onWay_zero]⟩
      rcases hSd with ⟨M, hP, h⟩ | ⟨Ξ', hG, β, b0, b1, h⟩
      · obtain ⟨β, b0, b1, h⟩ := h h0
        obtain ⟨e1, -⟩ := SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hg
        rw [← e1] at h
        obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h
        exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3⟩
      obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
      obtain rfl := gd_two (hg p hp) (hg p' hp') (hG p hp) (hG p' hp') hne
      rcases h with ⟨h1, -⟩ | ⟨-, f, hf, s, s0, h1, h3⟩ | ⟨-, h3⟩
      · exact absurd h1 h0
      · have s1 : s ≤ 1 := by
          have c1 := (C.facts (p := signalFor col x 0 Ξ' f) (Ξ := Ξ') hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl).1
          have c2 : rad Ξ' (x l) = s ^ 2 * rad Ξ' (signalFor col x 0 Ξ' f) := by
            rw [h1]; unfold rad onWay; simp only; ring
          rw [r0, c1] at c2
          nlinarith
        exact ⟨f, hf, s, s + β * (1 - s), s0.le, s1, by nlinarith, by nlinarith, h1, by rw [h3, ← way_ray, ← h1, onWay_one]⟩
      · obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h3
        exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3⟩
    obtain ⟨-, r1', r2', r3'⟩ := C.ray hq t0' t1' ht'
    have hside : 0 ≤ (x l).1 * (y' l).1 := by
      rw [ht, ht']; unfold onWay; simp only
      have : (0 + t * ((signalFor col x 0 Ξ q).1 - 0)) * (0 + t' * ((signalFor col x 0 Ξ q).1 - 0)) = t * t' * (signalFor col x 0 Ξ q).1 ^ 2 := by
        ring
      rw [this]; positivity
    refine build (fun ⟨_, k, k1, k2, k3, k4⟩ => ?_) (hB.near hy hlt (by linarith) hside ⟨by linarith, r2'⟩) (fun _ => by linarith)
      (.inr (.inl ⟨q, hq, t, t', t0, t1, t0', t1', ht, ht'⟩))
    have e := (C.ray hq t0 t1 ht).1
    rw [(C.facts I.al k1 k2 k3).1] at e
    have h1 : t = 1 := by nlinarith
    rw [h1, onWay_one] at ht
    obtain ⟨rfl, rfl⟩ := C.dec I.al hq k1 k2 (rk_pos (mem_palette col q)) (rk_le _ _) k3 ht
    have h7 : rowOf col Ξ a ≤ (y a).2 := k4
    linarith [I.wr]

end Se

end states

/-! ## Runs -/

section runs

open SevenReturns (Stay)
open SevenQuiet (looks_in)
open SevenOddHeld (look_turn event ExAt)
open SevenOddEnter (Soon Rests NearRow Entry Held rests_of_units near_of_close beside_until)
open SevenRowRest (Dropped cells_run)
open Settle (same_lead lead_one)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v θ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l i j a : Fin w.1.n} {s T t u : ℕ}

/-- The state at time `t` is `Pe`. -/
abbrev PeAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v θ : ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  Pe w.1.col (plc r α c t) (tgt r α c t) l v a θ

/-- The state at time `t` is `Se`. -/
abbrev SeAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  Se w.1.col (plc r α c t) (tgt r α c t) l v a

/-- The state at time `t` is `Served`. -/
abbrev ServedAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  Served w.1.col (plc r α c t) (tgt r α c t) l v a

/-- The leader has left the circle for ever. -/
abbrev Gone (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop := ∃ g b d, ExAt r α c v l t g b d

section going

variable (G : Going r α c v e l (fun j => j ≠ l) s T)

/-- **One event keeps the state `J`**, and with it calls and rests, or the leader leaves the circle. -/
structure Keeps (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l : Fin w.1.n) (s T : ℕ) (J : ℕ → Prop) : Prop where
  ba : ∀ t, s ≤ t → t ≤ T → J t → SevenOddHeld.Base w.1.col (plc r α c t) (tgt r α c t) l v
  step : ∀ t, s ≤ t → t ≤ T → J t → (J (t + 1) ∧
    Keep w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∨ Gone r α c v l (t + 1)

include G

theorem pe_step (ht : s ≤ t) (hT : t ≤ T) (I : PeAt r α c v θ l a t) (hS : ¬ ServedAt r α c v l a t) :
    (PeAt r α c v θ l a (t + 1) ∧
      Keep w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∨ Gone r α c v l (t + 1) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  obtain ⟨hne, hW⟩ := G.goes t ht hT I.ba
  unfold Gone PeAt ExAt
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · rw [h1] at C' ⊢
    exact .inl (I.move C h3 C')
  · rw [h3]
    by_cases hi : i = l
    · subst hi; exact I.lead_look C hS hne hW h1 h4 hT
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact I.foll_look C hS hW hi h1 h4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩

theorem se_step (ht : s ≤ t) (hT : t ≤ T) (I : SeAt r α c v l a t) :
    (SeAt r α c v l a (t + 1) ∧
      Keep w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∨ Gone r α c v l (t + 1) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  obtain ⟨hne, hW⟩ := G.goes t ht hT I.ba
  unfold Gone SeAt ExAt
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · rw [h1] at C' ⊢
    exact .inl (I.move C h3 C')
  · rw [h3]
    by_cases hi : i = l
    · subst hi; exact I.lead_look C hne hW h1 h4 hT
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact I.foll_look C hW hi h1 h4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩

/-- `Pe` until the leader is on the middle column with all others on their rows. -/
theorem keeps_pe (hS : ∀ t, s ≤ t → t ≤ T → PeAt r α c v θ l a t → ¬ ServedAt r α c v l a t) : Keeps r α c v l s T (PeAt r α c v θ l a) :=
  ⟨fun _ _ _ I => I.ba, fun t t1 t2 I => pe_step G t1 t2 I (hS t t1 t2 I)⟩

/-- `Pe` and then `Se`, if all others have the highest rank. -/
theorem keeps_se (hθ : 1 / 4 ≤ θ) (hi : ∀ j, j ≠ l → j ≠ a → rr w.1.col j = (palette w.1.col).card) :
    Keeps r α c v l s T fun t => PeAt r α c v θ l a t ∨ SeAt r α c v l a t := by
  refine ⟨fun t _ _ I => I.elim (fun I => I.ba) fun I => I.ba, fun t t1 t2 I => ?_⟩
  have key : SeAt r α c v l a t → ((PeAt r α c v θ l a (t + 1) ∨ SeAt r α c v l a (t + 1)) ∧
      Keep w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∨ Gone r α c v l (t + 1) :=
    fun I => (se_step G t1 t2 I).imp_left fun h => ⟨.inr h.1, h.2⟩
  rcases I with I | I
  · by_cases hS : ServedAt r α c v l a t
    · exact key (I.served hθ hi G.n5 hS)
    · exact (pe_step G t1 t2 I hS).imp_left fun h => ⟨.inl h.1, h.2⟩
  · exact key I

theorem gone_run (ht : s ≤ t) (E : Gone r α c v l t) (hu : t ≤ u) (hT : u ≤ T) : Gone r α c v l u := by
  obtain ⟨g, b, d, E⟩ := E; exact ⟨g, b, d, G.ex_run ht E hu hT⟩

variable {J : ℕ → Prop} (hJ : Keeps r α c v l s T J)
include hJ

/-- Follower `j` rests or is called; or the leader has left. -/
theorem idle_run (ht : s ≤ t) (hj : j ≠ l)
    (h : (J t ∧ (tgt r α c t j = plc r α c t j ∨ Cu w.1.col (plc r α c t) (tgt r α c t) l v j)) ∨ Gone r α c v l t)
    (hu : t ≤ u) (hT : u ≤ T) :
    (J u ∧ (tgt r α c u j = plc r α c u j ∨ Cu w.1.col (plc r α c u) (tgt r α c u) l v j)) ∨ Gone r α c v l u := by
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u hu ih =>
    rcases ih (by omega) with ⟨I, h⟩ | E
    · exact (hJ.step u (by omega) (by omega) I).imp_left fun ⟨I', K⟩ => ⟨I', K.1 j hj h⟩
    · exact .inr (gone_run G (by omega) E (Nat.le_succ u) hT)

/-- A call while the leader rests goes on; or the leader has left. -/
theorem call_run (ht : s ≤ t) (hj : j ≠ l)
    (h : (J t ∧ tgt r α c t l = plc r α c t l ∧
      (∀ i, i ≠ l → tgt r α c t i = plc r α c t i ∨ Cu w.1.col (plc r α c t) (tgt r α c t) l v i) ∧
      Cu w.1.col (plc r α c t) (tgt r α c t) l v j) ∨ Gone r α c v l t) (hu : t ≤ u) (hT : u ≤ T) :
    (J u ∧ tgt r α c u l = plc r α c u l ∧
      (∀ i, i ≠ l → tgt r α c u i = plc r α c u i ∨ Cu w.1.col (plc r α c u) (tgt r α c u) l v i) ∧
      Cu w.1.col (plc r α c u) (tgt r α c u) l v j) ∨ Gone r α c v l u := by
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u hu ih =>
    rcases ih (by omega) with ⟨I, h1, h3, h4⟩ | E
    · refine (hJ.step u (by omega) (by omega) I).imp_left fun ⟨I', K1, K2⟩ => ?_
      obtain ⟨k1, -, k3⟩ := K2 h1 h3
      exact ⟨I', k1, fun i hi => K1 i hi (h3 i hi), k3 j hj h4⟩
    · exact .inr (gone_run G (by omega) E (Nat.le_succ u) hT)

/-- **Such a run has fewer than six epochs.** -/
theorem short (hal : a ≠ l) (I : J s) (hE : r.EpochsBetween 6 s T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 5) hE
  obtain ⟨u2, e2, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u3, e3, hE⟩ := epochs_add 1 (b := 3) hE
  obtain ⟨u4, e4, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u5, e5, e6⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have l6 := epochs_le e6
  have rest : ∀ {t i}, s ≤ t → r.Looks t i → tgt r α c t i = plc r α c t i := fun ht h =>
    (look_turn G.pos G.adm G.n5 G.two (G.stay _ ht) h).1
  have all : ∀ t, s ≤ t → t ≤ T → J t ∨ Gone r α c v l t := fun t h1 h3 => by
    induction t, h1 using Nat.le_induction with
    | base => exact .inl I
    | succ t h1 ih =>
      rcases ih (by omega) with h | h
      · exact (hJ.step t h1 (by omega) h).imp_left And.left
      · exact .inr (gone_run G h1 h (Nat.le_succ t) h3)
  -- one epoch: the old moves have ended, also that of `a`
  have h1 : ∀ i, i ≠ l → (J u1 ∧ (tgt r α c u1 i = plc r α c u1 i ∨ Cu w.1.col (plc r α c u1) (tgt r α c u1) l v i)) ∨
      Gone r α c v l u1 := fun i hi => by
    obtain ⟨b, a1, a2, a3⟩ := looks_in e1 i
    exact idle_run G hJ a1 hi ((all b a1 (by omega)).imp_left fun h => ⟨h, .inl (rest a1 a3)⟩) a2.le (by omega)
  -- two epochs more: the leader has left
  have h3 : Gone r α c v l u3 := by
    obtain ⟨b, a1, a2, a3⟩ := looks_in e2 l
    have hyl := rest (by omega) a3
    by_cases hex : Gone r α c v l b
    · exact gone_run G (by omega) hex (by omega) (by omega)
    have ha := fun i hi => (idle_run G hJ l1 hi (h1 i hi) a1 (by omega)).resolve_right hex
    have I := (ha a hal).1
    obtain ⟨j, hj, hjp⟩ : ∃ j, j ≠ l ∧ tgt r α c b j ≠ plc r α c b j := by
      by_contra hno
      push Not at hno
      exact (G.goes b (by omega) (by omega) (hJ.ba b (by omega) (by omega) I)).1 (funext fun j => by
        by_cases hj : j = l
        · rw [hj]; exact hyl
        · exact hno j hj)
    obtain ⟨d, d1, d2, d3⟩ := looks_in e3 j
    rcases call_run G hJ (u := d) (by omega) hj (.inl ⟨I, hyl, fun i hi => (ha i hi).2, (ha j hj).2.resolve_left hjp⟩) (by omega) (by omega) with
      ⟨I', k1, k3, k4⟩ | E
    · exfalso
      refine (G.goes d (by omega) (by omega) (hJ.ba d (by omega) (by omega) I')).1 (funext fun i => ?_)
      by_cases hi : i = l
      · rw [hi]; exact k1
      rcases k3 i hi with h | h
      · exact h
      · rw [(G.fix (by omega)).cu_one hi hj h k4]; exact rest (by omega) d3
    · exact gone_run G (by omega) E (by omega) (by omega)
  obtain ⟨g, b', d', E⟩ := h3
  -- one epoch: it is outside the circle
  obtain ⟨a4, x1, x2, x3⟩ := looks_in e4 l
  have E4 := G.ex_run (by omega) E x1 (by omega)
  have far4 : 1 / 9 < rad v (plc r α c a4 l) := by rw [← rest (by omega) x3]; exact E4.dy
  -- one epoch: all followers rest
  have h5 : ∀ i, i ≠ l → tgt r α c u5 i = plc r α c u5 i := fun i hi => by
    obtain ⟨a5, z1, z2, z3⟩ := looks_in e5 i
    have E5 := G.ex_run (by omega) E4 (u := a5) (by omega) (by omega)
    exact (G.far_run (by omega) E5 (G.far_run (by omega) E4 far4 (by omega) (by omega)).1 z2.le (by omega)).2 i hi (rest (by omega) z3)
  -- one epoch: the leader rests too
  obtain ⟨a6, z1, z2, z3⟩ := looks_in e6 l
  have E5 := G.ex_run (by omega) E4 (u := u5) (by omega) (by omega)
  have E6 := G.ex_run (by omega) E5 z1 (by omega)
  have f6 := (G.far_run (by omega) E5 (G.far_run (by omega) E4 far4 (by omega) (by omega)).1 z1 (by omega)).2
  refine (G.goes a6 (by omega) (by omega) E6.ba).1 (funext fun i => ?_)
  by_cases hi : i = l
  · rw [hi]; exact rest (by omega) z3
  · exact f6 i hi (h5 i hi)

end going

/-- All followers together have three robots and two colours. -/
theorem crew_all {n m : ℕ} {col : Fin n → Fin m} (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (l : Fin n) :
    Three3 col l fun j => j ≠ l := by
  refine ⟨fun _ h => h, fun i j => ?_, SevenSpanMid.two_ranks h2 htw l⟩
  obtain ⟨k, h1, h3, h4⟩ := fourth hn l i j
  exact ⟨k, h1, h3, h4⟩

/-- What the first state gives: a run that is not over, never at rest, with `v` as its level. -/
theorem start_pe (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 2) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j) (hθ : 0 ≤ θ)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧ (tgt r α c s a).2 < rowOf w.1.col v a - θ)
    (hno : ¬ Soon r α c (ρ * α) s T) : ∃ e, Going r α c v e l (fun j => j ≠ l) s T ∧ PeAt r α c v θ l a s := by
  obtain ⟨hα, e, he⟩ := id hFr
  have hst : Stay r α c e s := ⟨hα, he⟩
  have st : ∀ t ≥ s, Stay r α c e t := SevenReturns.stay_run hr hn h2 hst
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨hρ, hρ'⟩ := hρ
  have fx : ∀ t ≥ s, Fix w.1.col (plc r α c t) (tgt r α c t) e l := fun t t1 =>
    ⟨ho, hn, h2, w.2.2.2, fun j => ((st t t1).2 j).1, fun j => ((st t t1).2 j).2, SevenReturns.lead_same hn hst (st t t1) hl⟩
  refine ⟨e, ⟨hδ, hr, hn, ho, h2, st, hl, crew_all hn h2 w.2.2.2 l, fun t t1 t2 B => ?_⟩, ?_⟩
  · have hN : NearRow r α (ρ * α) t := near_of_close (c := c) hα fun i => by
      change |(plc r α c t i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
      by_cases hi : i = l
      · rw [hi, abs_le, abs_le]
        obtain ⟨a1, a2⟩ := B.xl
        obtain ⟨b1, b2⟩ := B.yl
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · obtain ⟨a1, a2, a3⟩ := B.fo i hi
        rw [abs_le, abs_le]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    refine ⟨fun h => hno ⟨t, t1, t2, .inr (rests_of_units (c := c) ho hα h), hN⟩, fun h => hno ⟨t, t1, t2, .inl (.inr (.inl ?_)), hN⟩⟩
    exact B.settled (fx t t1) h
  have C := fx s le_rfl
  have hyl := hrest l hal.symm
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩ := hSr
  obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  have hle : ∀ j, (rr w.1.col j : ℝ) ≤ (palette w.1.col).card := fun j => by exact_mod_cast rk_le _ _
  have rng : ∀ j, j ≠ l → rowOf w.1.col v j ≤ (plc r α c s j).2 ∧ (plc r α c s j).2 ≤ v := fun j hj => by
    have hrw := row_eq w.1.col v j
    have := rr_one w.1.col j
    rcases hall j hj with h | h | ⟨h, h', -⟩
    · rw [h]; exact ⟨by linarith, le_rfl⟩
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · exact ⟨h.le, h'.le⟩
  refine ⟨⟨fun j hj => ?_, ⟨by linarith, r2⟩, ?_, ?_, ?_, fun _ => .inl ?_⟩, hal, hθ, hw.2.2, fun j h1 h3 => ?_,
    fun _ _ => ?_, ?_⟩
  · by_cases hja : j = a
    · rw [hja]; exact ⟨by have := hw.1; unfold row at this; linarith, hw.2.1, (rng a hal).2⟩
    · obtain ⟨h1, h3⟩ := rng j hj
      rw [hrest j hja]
      rw [row_eq] at h1
      exact ⟨by linarith [hle j], le_rfl, h3⟩
  · rw [hyl]; exact ⟨by linarith, r2⟩
  · rw [hyl]; exact mul_self_nonneg _
  · rw [hyl]; exact id
  · rw [hyl]; linarith
  · rcases hall j h1 with h | h | ⟨-, -, h⟩
    · exact .inl ⟨hrest j h3, .inl h⟩
    · exact .inl ⟨hrest j h3, .inr h⟩
    · exact .inr ⟨hyl, _, rk_pos (mem_palette w.1.col j), rk_le _ _, h, by rw [hrest j h3]; exact (rng j h1).1⟩
  · rw [hyl]; exact ⟨r1, r1⟩
  · by_cases h0 : (plc r α c s l).1 = 0
    · exact .inr (.inr ⟨h0, .inr (by rw [hyl])⟩)
    · exact .inl ⟨h0, by rw [hyl]; exact Out.self h0⟩

/-- **One wrong call is pending, odd `n ≥ 5`: within six epochs the start is over, or all robots rest, or the leader is on the middle column
while all others rest on their rows and `a` is not above its right row.**  At time `s` the places are those of a service under `v`, all robots but `a`
rest, and the target of `a` is below its right row under `v`, not below the lowest row.  `ρ` is any height with `v ≤ ρ ≤ v + 1/2`; it only says what
"near the row" means. -/
theorem one_pending (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 2) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧ (tgt r α c s a).2 < rowOf w.1.col v a)
    (hE : r.EpochsBetween 6 s T) :
    Soon r α c (ρ * α) s T ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ ServedAt r α c v l a t := by
  by_contra hno
  push Not at hno
  obtain ⟨hno, hno'⟩ := hno
  obtain ⟨e, G, I⟩ := start_pe (θ := 0) hδ hr ho hn h2 hFr hl hSr hρ hal hrest le_rfl (by rw [sub_zero]; exact hw) hno
  exact short G (keeps_pe G fun t t1 t2 _ => hno' t t1 t2) hal I hE

/-- **One wrong call is pending and all others have one colour, odd `n ≥ 5`: within six epochs the start is over or all robots rest**, no exception.
The target of `a` is more than `1/4` below its right row: a hypothesis, which a move that stops early need not satisfy. -/
theorem one_pending_colour (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 2) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hone : ∀ i j, i ≠ l → i ≠ a → j ≠ l → j ≠ a → w.1.col i = w.1.col j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧
      (tgt r α c s a).2 < rowOf w.1.col v a - 1 / 4) (hE : r.EpochsBetween 6 s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  obtain ⟨e, G, I⟩ := start_pe (θ := 1 / 4) hδ hr ho hn h2 hFr hl hSr hρ hal hrest (by norm_num) hw hno
  have hi : ∀ j, j ≠ l → j ≠ a → rr w.1.col j = (palette w.1.col).card := fun j j1 j2 => by
    rcases I.kin (G.fix le_rfl) with ⟨p, q, ⟨p1, p2⟩, ⟨q1, q2⟩, hpq, -⟩ | ⟨k, hk, -, hκ⟩
    · exact absurd (by unfold rr; rw [hone p q p1 p2 q1 q2]) hpq
    · exact le_antisymm (rk_le _ _) (hκ.trans (hk j j1 j2).ge)
  exact short G (keeps_se G le_rfl hi) hal (.inl I) hE

/-! ### From a state `Held` -/

/-- **What `Held` gives at `t₁`**, if the leader sees the places of a service under `v` and one follower `a` has a target below its right row:
the start is over before, or the targets are not above the places, the level is at most the old row `ρ`, and not `1/2` below it. -/
theorem held_level (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j) (hw : (tgt r α c t₁ a).2 < rowOf w.1.col v a) (hT : t₁ ≤ T) :
    Soon r α c (ρ * α) s T ∨
      Leads (plc r α c t₁) 0 l ∧ (v ≤ ρ ∧ ρ ≤ v + 1 / 2) ∧ (tgt r α c t₁ a).2 ≤ (plc r α c t₁ a).2 := by
  have hα := hFr.1
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  have ld : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) H.lead
  have hl : Leads (plc r α c t₁) 0 l := ld t₁ hst
  have inn : ∀ {j}, j ≠ l → Inner w.1.n (plc r α c t₁ j).1 := fun hj => (foll_iff ho hn (hc t₁ hst) hl).2 hj
  have onc : ∀ {j}, j ≠ l → OnCol w.1.n (plc r α c t₁ j).1 := fun hj => SevenSpanOdd.on_col (hc t₁ hst) (inn hj)
  have hrow := row_eq w.1.col v a
  have hk := rr_one w.1.col a
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩ := hSr
  obtain ⟨-, s1, s2, s3, -⟩ := sig_facts ho (onc hq) (inn hq).foll (rk_pos (mem_palette w.1.col q)) (rk_le _ _) v
  have side : ∀ {j}, j ≠ l → 0 < (signalFor w.1.col (plc r α c t₁) 0 v j).1 * (plc r α c t₁ j).1 := fun {j} hj =>
    SevenSpanMid.sig_side ho (onc hj) (inn hj).foll (rk_pos (mem_palette w.1.col j)) (rk_le _ _) v
  have e1 : (plc r α c t₁ l).1 = t * (signalFor w.1.col (plc r α c t₁) 0 v q).1 := by rw [ht]; unfold onWay; simp only; ring
  have e2 : v - 1 / 3 ≤ (plc r α c t₁ l).2 := by
    have : (plc r α c t₁ l).2 = v + t * ((signalFor w.1.col (plc r α c t₁) 0 v q).2 - v) := by rw [ht]; rfl
    have h3 : v - 1 / 3 < (signalFor w.1.col (plc r α c t₁) 0 v q).2 := s2
    rw [this]; nlinarith
  obtain ⟨t₀, a1, a2, hD, hcase⟩ := H.drop
  obtain ⟨hdr, hle⟩ := id hD
  obtain ⟨hyl, h25⟩ := hle l (ld t₀ a1)
  rcases hcase with ⟨h0, rfl⟩ | ⟨h0, -, mno⟩
  · exfalso
    have b1 := (hdr.foll a (inn hal)).1
    have b2 := (hdr.lead l hl).1.le
    change ρ - 1 / 10 ≤ (tgt r α c t₁ a).2 at b1
    change (plc r α c t₁ l).2 ≤ ρ at b2
    linarith
  have one : ∀ t ≥ s, ∀ {l'}, Leads (placesAt r α c t) 0 l' → l' = l := fun t ht {l'} h => lead_one hn (hc t ht) h (ld t ht)
  have hB := hdr.beside (κ := (palette w.1.col).card) fun l₁ h1 => by rw [one t₀ a1 h1]; exact ⟨hyl, h0, h25.ne⟩
  rcases beside_until hδ hr ho hn h2 (fr t₀ a1) hB (fun t h1 h3 l₁ h4 => by rw [one t (by omega) h4]; exact mno t h1 h3) a2 with
    hB | ⟨u, u1, u3, hO, hB⟩
  swap
  · exact .inl ⟨u, by omega, by omega, .inl hO, near_of_close hα (hB.close ho hn (hc u (by omega)))⟩
  right
  have b2 : (plc r α c t₁ l).2 ≤ ρ := (hB.lead l hl).1.2
  have hx0 : (plc r α c t₁ l).1 ≠ 0 := (hB.lead l hl).1.1
  refine ⟨hl, ?_, (hB.foll a (inn hal)).1.2.1⟩
  have tpos : 0 < t := lt_of_le_of_ne t0 fun h => hx0 (by rw [e1, ← h, zero_mul])
  obtain ⟨j, hj, hm⟩ := SevenSpanMid.mirror ho hn (hc t₁ hst) hl hq
  change (plc r α c t₁ j).1 = -(plc r α c t₁ q).1 at hm
  have opp : (plc r α c t₁ j).1 * (plc r α c t₁ l).1 < 0 := by
    rw [hm, e1]; nlinarith [mul_pos tpos (side hq)]
  obtain ⟨⟨-, -, c3⟩, c4⟩ := hB.foll j (inn hj)
  have c4 := c4 l hl opp
  change (plc r α c t₁ j).2 ≤ ρ at c3
  change ρ - 1 / 10 ≤ (tgt r α c t₁ j).2 at c4
  by_cases hja : j = a
  · exfalso; rw [hja] at c4; linarith
  rw [hrest j hja] at c4
  rcases hall j hj with h | h | ⟨-, -, h⟩
  · rw [← h]; constructor <;> linarith
  · exfalso
    have := row_eq w.1.col v j
    have := rr_one w.1.col j
    linarith
  · exfalso
    have h1 : plc r α c t₁ l = signalFor w.1.col (plc r α c t₁) 0 v j := h
    have := side hj
    rw [← h1] at this
    linarith [mul_comm (plc r α c t₁ l).1 (plc r α c t₁ j).1]

/-- **From a state `Held` with exactly one pending follower**, odd `n ≥ 5`: at `t₁` the leader sees the places of a service under `v`, all robots but `a`
rest, and the target of `a` is below its right row and not below the lowest row.  Then within six epochs the start is over, or all robots rest, near the
old row; or the leader is on the middle column, all others rest on their rows, and `a` is not above its right row. -/
theorem held_one (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a) (hE : r.EpochsBetween 6 t₁ T) :
    Soon r α c (ρ * α) s T ∨ ∃ t, t₁ ≤ t ∧ t ≤ T ∧ ServedAt r α c v l a t := by
  rcases held_level hδ hr ho hn h2 hFr H hst hSr hal hrest hw.2 (epochs_le hE) with h | ⟨hl, hρ, hle⟩
  · exact .inl h
  · exact (one_pending hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr t₁ hst) hl hSr hρ hal hrest ⟨hw.1, hle, hw.2⟩ hE).imp_left
      fun ⟨u, u1, u2, h⟩ => ⟨u, by omega, u2, h⟩

/-- **From a state `Held` with one pending follower, all other followers of one colour**, odd `n ≥ 5`: within six epochs the start is over or all robots
rest, near the old row. -/
theorem held_colour (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hone : ∀ i j, i ≠ l → i ≠ a → j ≠ l → j ≠ a → w.1.col i = w.1.col j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4) (hE : r.EpochsBetween 6 t₁ T) :
    Soon r α c (ρ * α) s T := by
  rcases held_level hδ hr ho hn h2 hFr H hst hSr hal hrest (by linarith [hw.2]) (epochs_le hE) with h | ⟨hl, hρ, hle⟩
  · exact h
  · obtain ⟨u, u1, u2, h⟩ := one_pending_colour hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr t₁ hst) hl hSr hρ hal hrest hone
      ⟨hw.1, hle, hw.2⟩ hE
    exact ⟨u, by omega, u2, h⟩

/-- **Five robots, the pending follower and the leader are the only two robots of their colour**: `held_colour` applies, since the other three
then have one colour. -/
theorem held_five (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h5 : w.1.n = 5) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j) (hcol : ∀ j, w.1.col j = w.1.col a ↔ j = a ∨ j = l)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4) (hE : r.EpochsBetween 6 t₁ T) :
    Soon r α c (ρ * α) s T := by
  refine held_colour hδ hr (by rw [h5]; decide) h5.ge h2 hFr H hst hSr hal hrest (fun i j i1 i2 j1 j2 => ?_) hw hE
  by_contra hij
  obtain ⟨i', p1, p2⟩ := w.2.2.2 i
  obtain ⟨j', q1, q2⟩ := w.2.2.2 j
  have hi : ¬ w.1.col i = w.1.col a := fun h => ((hcol i).1 h).elim i2 i1
  have hj : ¬ w.1.col j = w.1.col a := fun h => ((hcol j).1 h).elim j2 j1
  have hl : w.1.col l = w.1.col a := (hcol l).2 (.inr rfl)
  have hc : ({a, l, i, i', j, j'} : Finset (Fin w.1.n)).card = 6 := by
    have ne : ∀ {p q : Fin w.1.n}, w.1.col p ≠ w.1.col q → p ≠ q := fun h h' => h (by rw [h'])
    have a1 : a ≠ i := ne fun h => hi h.symm
    have a2 : a ≠ i' := ne fun h => hi (p2.symm.trans h.symm)
    have a3 : a ≠ j := ne fun h => hj h.symm
    have a4 : a ≠ j' := ne fun h => hj (q2.symm.trans h.symm)
    have b1 : l ≠ i := i1.symm
    have b2 : l ≠ i' := ne fun h => hi (p2.symm.trans (h.symm.trans hl))
    have b3 : l ≠ j := j1.symm
    have b4 : l ≠ j' := ne fun h => hj (q2.symm.trans (h.symm.trans hl))
    have c1 : i ≠ j := ne hij
    have c2 : i ≠ j' := ne fun h => hij (h.trans q2)
    have c3 : i' ≠ j := ne fun h => hij (p2.symm.trans h)
    have c4 : i' ≠ j' := ne fun h => hij (p2.symm.trans (h.trans q2))
    simp [hal, a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, p1.symm, q1.symm]
  have := Finset.card_le_univ ({a, l, i, i', j, j'} : Finset (Fin w.1.n))
  rw [hc, Fintype.card_fin, h5] at this
  omega

end runs

end SevenOddPending

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
