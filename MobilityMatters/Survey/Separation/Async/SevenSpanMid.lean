module

public import MobilityMatters.Survey.Separation.Async.SevenSpanOdd

@[expose] public section

/-!
# Seventh revision for `separation/async`: `Span` for odd `n`, runs whose leader starts exactly on the middle column

Hub task 7207, which finishes task 7202 (`Async/SevenSpanOdd.lean`).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own
seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or
wrong.  No survey row is booked.

`κ` is the number of colours; heights are in grid units.

| source | Lean | status |
|---|---|---|
| ours, S2 of task 7113 for odd `n`, the leader starts on the middle column (`SevenSpanOdd.SpanMid`): before the first clean state no target is more than `3 κ + 3` below the start or `κ + 1` above it | `SevenSpanMid.spanMid` | PROVED, no hypothesis |
| the same bounds for odd `n` and every start in a frame, the text of `SevenQuiet.SpanOdd` word by word | `SevenSpanMid.spanOdd` | PROVED, no hypothesis (`SevenQuiet` is not imported) |
| `SevenQuiet.QuietEndsOdd` (a stretch in which no leader has a good view ends in time, odd `n`) | | NOT STATED here: it is `SevenQuiet.quietEnds_odd` applied to `spanOdd`, but importing `SevenQuiet` gives an import closure above the 97 files allowed |
| ours, on the rules of p. 188: one *Look* of a follower while the leader is on the middle column | `SevenSpanMid.last_look` | PROVED; hypothesis: no complete break in the state |
| ours, on the rules of p. 188: one *Look* of the leader on, or beside, the middle column | `SevenSpanMid.col_look`, `SevenSpanMid.off_look` | PROVED, no hypothesis on the run |
| ours: an idle state with the leader on `(0, Ξ)` and every follower on `Ξ` or on its row is clean | `SevenSpanMid.clean_mid` | PROVED |
| ours: the invariant `Jv` along a run | `SevenSpanMid.jv_run` | PROVED; hypothesis: no clean state and no complete break before |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `InsideEnds`, `CrossEnds`, `StartEnds`, `StartLength` | | not used |

## The idea

It is enough that, up to the first clean state or complete break, some follower is at most `3/10` below the start
(`SevenFirstTargets.low_of_top`, `SevenDrift.span_run`: `κ + 4/5 + 2 κ + 21/10 ≤ 3 κ + 3`).  Here it is `1/4`.

While the leader is on the middle column a follower moves only by a last signal, of at most `1/4`.  Such a signal reads a level
`M`: the other followers are on their rows `M - rank`, up to `1/4` below, and those that are not exactly there are equally
far out.  The states before the first call are

1. `Fz`: no follower has moved;
2. `Rt`: all last signals were for the right ranks.  Every follower stays in `[M - rank - 1/4, M - rank]`; the leader may
   leave the middle column and come back;
3. `Wr`: a follower `i` took a wrong rank `k` for its own.  Then no other follower can give a last signal.

A call under `M + 1/2` for a wrong rank gives `Cl`: the leader only goes outwards on one height, and there is no second call.
Any other call is under the height of the followers that are not called, which then have one rank `c`.  If one of them still had
a pending last signal downwards, the leader would have the rank `c` too, and the colour of the called follower would have
no second robot; but every colour has two (`no_twin`).  So all are idle, and `SevenSpanOdd.Inv` holds from there on with
the current places as the start (`Tail`).

## Search: evidence, not a proof

Before the proof: own C++ port of the literal rule, long double with a tolerance, **not exact arithmetic**, 16 CPU-minutes,
the leader starts on the middle column, `(n, κ) = (5, 2)` (two seeds), `(7, 2)`, `(7, 3)`: `66` million starts, no violation.
Control: the same port, `n = 6`, two runs of 45 s on `3.4` million starts each: one finds the transient homecoming of task 7160
(once), the other does not; so the search sees such faults only rarely.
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

namespace SevenSpanMid

open SevenSpan (Look Event Calm Back plc tgt)
open SevenSpanOdd (Srv Out Called1 Silent Inv foll_iff on_col same_col col_at fourth sig_facts sig_dec sig_up offs_mid own_mid)

/-! ## Numbers and columns -/

section states

variable {n m : ℕ} {x y x' y' s : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {z : ℝ × ℝ}
  {M M' Ξ : ℝ} {k : ℕ}

theorem nat_near {p q : ℕ} (h1 : (p : ℝ) < q + 1) (h2 : (q : ℝ) < p + 1) : p = q := by
  have a : p < q + 1 := by exact_mod_cast h1
  have b : q < p + 1 := by exact_mod_cast h2
  omega

theorem nat_half {p q : ℕ} (h1 : (p : ℝ) ≤ q + 1 / 2) (h2 : (q : ℝ) + 1 / 4 ≤ p) : False := by
  have b : q < p := by
    have : (q : ℝ) < p := by linarith
    exact_mod_cast this
  have : (q : ℝ) + 1 ≤ p := by exact_mod_cast b
  linarith

/-- The rank of the colour of robot `j`. -/
abbrev rr (col : Fin n → Fin m) (j : Fin n) : ℕ := rk (palette col) (col j)

theorem row_eq (col : Fin n → Fin m) (Ξ : ℝ) (j : Fin n) : rowOf col Ξ j = Ξ - rr col j - 1 / 2 := by
  unfold rowOf row; ring

theorem rr_one (col : Fin n → Fin m) (j : Fin n) : (1 : ℝ) ≤ rr col j := by exact_mod_cast rk_pos (mem_palette col j)

theorem rr_col (h : rr col i = rr col j) : col i = col j := rk_inj (mem_palette col i) (mem_palette col j) h

theorem foll_ne (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hj : j ≠ l) : 1 / 2 < |(x j).1| := by
  have h := (foll_iff ho hn hc hl).2 hj 0 hl.1
  unfold Wide at h
  rw [ite_eq_left rfl] at h
  exact not_le.1 h

theorem foll_zero (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hj : j ≠ l) : (x j).1 ≠ 0 :=
  fun h => by have := foll_ne ho hn hc hl hj; rw [h, abs_zero] at this; linarith

/-- The follower on the other side, equally far. -/
theorem mirror (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hj : j ≠ l) :
    ∃ j', j' ≠ l ∧ (x j').1 = -(x j).1 := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h1 := col_at hc ((foll_iff ho hn hc hl).2 hj)
  have hp := (e j).isLt
  have h2 := hc (e.symm ⟨n - 1 - (e j : ℕ), by omega⟩)
  rw [Equiv.apply_symm_apply] at h2
  have cast : ((n - 1 - (e j : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 - (e j : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  simp only at h2
  have key : (x (e.symm ⟨n - 1 - (e j : ℕ), by omega⟩)).1 = -(x j).1 := by
    rcases h2 with ⟨hb, -⟩ | ⟨-, h'⟩
    · exfalso
      have := (base_odd ho).1 hb
      rw [cast, hh] at this
      refine foll_zero ho hn hc hl hj ?_
      rw [h1, hh]; linarith
    · rw [h', h1, cast, hh]; ring
  refine ⟨_, fun h => ?_, key⟩
  have w := hl.2
  unfold Wide at w
  rw [ite_eq_left rfl, ← h, key, abs_neg] at w
  linarith [foll_ne ho hn hc hl hj]

theorem abs_cases (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hi : i ≠ l) (hj : j ≠ l)
    (h : |(x i).1| = |(x j).1|) : i = j ∨ (x i).1 = -(x j).1 :=
  (abs_eq_abs.1 h).imp (same_col hc ((foll_iff ho hn hc hl).2 hi) ((foll_iff ho hn hc hl).2 hj)) id

/-- If all followers with `F` are equally far out, a follower without `F` is left beside two of one side. -/
theorem ex_two (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) {F : Fin n → Prop}
    (hF : ∀ j g, j ≠ l → g ≠ l → F j → F g → |(x j).1| = |(x g).1|) (hi : i ≠ l) (hj : j ≠ l)
    (h : i = j ∨ 0 < (x i).1 * (x j).1) : ∃ g, g ≠ l ∧ g ≠ i ∧ g ≠ j ∧ ¬ F g := by
  obtain ⟨i', hi', ei⟩ := mirror ho hn hc hl hi
  have i0 := foll_zero ho hn hc hl hi
  have ii : i' ≠ i := fun h => i0 (by rw [h] at ei; linarith)
  by_cases hij : i = j
  · subst hij
    by_cases h1 : F i'
    swap
    · exact ⟨i', hi', ii, ii, h1⟩
    obtain ⟨g, g1, g2, g3⟩ := fourth hn l i i'
    refine ⟨g, g1, g2, g2, fun h2 => ?_⟩
    have := hF g i' g1 hi' h2 h1
    rcases abs_cases ho hn hc hl g1 hi' this with h | h
    · exact g3 h
    · rw [ei, neg_neg] at h
      exact g2 (same_col hc ((foll_iff ho hn hc hl).2 g1) ((foll_iff ho hn hc hl).2 hi) h)
  have h := h.resolve_left hij
  obtain ⟨j', hj', ej⟩ := mirror ho hn hc hl hj
  have j0 := foll_zero ho hn hc hl hj
  have jj : j' ≠ j := fun h => j0 (by rw [h] at ej; linarith)
  have ij : i' ≠ j := fun h' => by rw [← h', ei] at h; nlinarith [sq_nonneg (x i).1]
  have ji : j' ≠ i := fun h' => by rw [← h', ej] at h; nlinarith [sq_nonneg (x j).1]
  by_cases h1 : F i'
  swap
  · exact ⟨i', hi', ii, ij, h1⟩
  refine ⟨j', hj', ji, jj, fun h2 => ?_⟩
  have := hF i' j' hi' hj' h1 h2
  rw [ei, ej, abs_neg, abs_neg] at this
  rcases abs_cases ho hn hc hl hi hj this with h' | h'
  · exact hij h'
  · rw [h'] at h; nlinarith [sq_nonneg (x j).1]

/-- Beside `a` and `i` there is a follower that is not as far out as `a`. -/
theorem ex_avoid (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (ha : a ≠ l) (i : Fin n) :
    ∃ g, g ≠ l ∧ g ≠ a ∧ g ≠ i ∧ |(x g).1| ≠ |(x a).1| := by
  obtain ⟨a', ha', ea⟩ := mirror ho hn hc hl ha
  obtain ⟨g, g1, g2, g3⟩ := fourth hn l a a'
  have ne : |(x g).1| ≠ |(x a).1| := fun h => by
    rcases abs_cases ho hn hc hl g1 ha h with h | h
    · exact g2 h
    · exact g3 (same_col hc ((foll_iff ho hn hc hl).2 g1) ((foll_iff ho hn hc hl).2 ha') (h.trans ea.symm))
  by_cases hgi : g = i
  · obtain ⟨g', h1, eg⟩ := mirror ho hn hc hl g1
    have ne' : |(x g').1| ≠ |(x a).1| := by rw [eg, abs_neg]; exact ne
    refine ⟨g', h1, fun h => ne' (by rw [h]), fun h => ?_, ne'⟩
    rw [h, ← hgi] at eg
    exact foll_zero ho hn hc hl g1 (by linarith)
  · exact ⟨g, g1, g2, hgi, ne⟩

/-- The followers have two colours. -/
theorem two_ranks (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (l : Fin n) :
    ∃ i j, i ≠ l ∧ j ≠ l ∧ rr col i ≠ rr col j := by
  have key : ∀ i, ∃ j, j ≠ l ∧ col j = col i := fun i => by
    by_cases h : i = l
    · obtain ⟨j, a, b⟩ := htw i; exact ⟨j, h ▸ a, b⟩
    · exact ⟨i, h, rfl⟩
  obtain ⟨a, b, hab⟩ := h2
  obtain ⟨a', h1, e1⟩ := key a
  obtain ⟨b', h3, e3⟩ := key b
  exact ⟨a', b', h1, h3, fun h => hab (by rw [← e1, ← e3]; exact rr_col h)⟩

/-! ## The pattern of the last signals -/

/-- **The followers of `F` are on their rows for the level `M`**, up to `1/4` below, and those below are equally far out. -/
def Pat (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (F : Fin n → Prop) (M : ℝ) : Prop :=
  (∀ j, F j → M - rr col j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ M - rr col j) ∧
    ∀ j g, F j → F g → (x j).2 ≠ M - rr col j → (x g).2 ≠ M - rr col g → |(x j).1| = |(x g).1|

theorem Pat.mono {F F' : Fin n → Prop} (h : Pat col x F M) (hF : ∀ j, F' j → F j) : Pat col x F' M :=
  ⟨fun j hj => h.1 j (hF j hj), fun j g hj hg => h.2 j g (hF j hj) (hF g hg)⟩

theorem Pat.exact (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hi : i ≠ l)
    (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : ∃ g, g ≠ l ∧ g ≠ i ∧ (x g).2 = M - rr col g := by
  obtain ⟨g, g1, g2, -, g3⟩ := ex_two ho hn hc hl (F := fun j => (j ≠ l ∧ j ≠ i) ∧ (x j).2 ≠ M - rr col j)
    (fun j g _ _ h1 h2 => h.2 j g h1.1 h2.1 h1.2 h2.2) hi hi (.inl rfl)
  exact ⟨g, g1, g2, by_contra fun h => g3 ⟨⟨g1, g2⟩, h⟩⟩

theorem pat_one (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hi : i ≠ l)
    (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) (h' : Pat col x (fun j => j ≠ l ∧ j ≠ i) M') : M = M' := by
  obtain ⟨g, g1, g2, g3⟩ := h.exact ho hn hc hl hi
  obtain ⟨f, f1, f2, f3⟩ := h'.exact ho hn hc hl hi
  have := (h'.1 g ⟨g1, g2⟩).2
  have := (h.1 f ⟨f1, f2⟩).2
  linarith

/-- The follower `j` is good for `Ξ`. -/
abbrev Gd (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) (j : Fin n) : Prop := (x j).2 = Ξ ∨ (x j).2 = rowOf col Ξ j

/-- A follower on its row for the level `M` that is good for `Ξ`. -/
theorem gd_exact (h : (x j).2 = M - rr col j) (hg : Gd col x Ξ j) : Ξ = M + 1 / 2 ∨ Ξ = M - rr col j := by
  rcases hg with hg | hg
  · right; linarith
  · left; rw [row_eq] at hg; linarith

/-- A follower near the row of rank `k` that is good for `M + 1/2` is on this row, and `k` is its rank. -/
theorem gd_high (h1 : M - k - 1 / 4 ≤ (x j).2) (h2 : (x j).2 ≤ M - k) (hg : Gd col x (M + 1 / 2) j) :
    k = rr col j ∧ (x j).2 = M - k := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases hg with hg | hg
  · linarith
  · rw [row_eq] at hg
    have : k = rr col j := nat_near (by linarith) (by linarith)
    refine ⟨this, ?_⟩
    rw [hg, this]; ring

/-- A follower near the row of rank `k` that is good for `M - c` is there, and `k = c`. -/
theorem gd_low {c : ℕ} (h1 : M - k - 1 / 4 ≤ (x j).2) (h2 : (x j).2 ≤ M - k) (hg : Gd col x (M - c) j) :
    k = c ∧ (x j).2 = M - k := by
  rcases hg with hg | hg
  · have : k = c := nat_near (by linarith) (by linarith)
    exact ⟨this, by rw [hg, this]⟩
  · rw [row_eq] at hg
    exact (nat_half (p := k) (q := c + rr col j) (by push_cast; linarith) (by push_cast; linarith)).elim

/-- **All followers good, in a pattern**: they are all on their rows. -/
theorem pat_good (ho : Odd n) (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h : Pat col x (fun j => j ≠ l) M) (hg : ∀ j, j ≠ l → Gd col x Ξ j) :
    Ξ = M + 1 / 2 ∧ ∀ j, j ≠ l → (x j).2 = rowOf col Ξ j := by
  obtain ⟨p, q, hp, hq, hpq⟩ := two_ranks h2 htw l
  obtain ⟨g, g1, -, g3⟩ := (h.mono (F' := fun j => j ≠ l ∧ j ≠ p) fun j hj => hj.1).exact ho hn hc hl hp
  rcases gd_exact g3 (hg g g1) with h' | h'
  · subst h'
    refine ⟨rfl, fun j hj => ?_⟩
    have := (gd_high (h.1 j hj).1 (h.1 j hj).2 (hg j hj)).2
    rw [this, row_eq]; ring
  · exfalso
    subst h'
    exact hpq ((gd_low (h.1 p hp).1 (h.1 p hp).2 (hg p hp)).1.trans (gd_low (h.1 q hq).1 (h.1 q hq).2 (hg q hq)).1.symm)

/-! ## What a pattern in the view says -/

/-- A pattern of the rules, read by a robot at the height `v`. -/
theorem pat_of (ho : Odd n) {S : GridView m} {F : Fin n → Prop} {v : ℝ} (hS : ∀ j, F j → (lower v x j, col j) ∈ S)
    (hF : ∀ j, F j → Foll n (x j).1) (h : OnePattern n (palette col) S Ξ) : Pat col x F (Ξ + v - 1 / 2) := by
  have base : ∀ j, F j → |off (palette col) Ξ (lower v x j, col j)| ≤ 1 / 4 ∧
      (off (palette col) Ξ (lower v x j, col j) ≠ 0 → Closest n S (lower v x j, col j) 0 ∧
        off (palette col) Ξ (lower v x j, col j) < 0) := fun j hj => by
    obtain ⟨h1, h2⟩ := h.1.2.1 _ (hS j hj) (hF j hj)
    refine ⟨h1, fun h0 => ?_⟩
    obtain ⟨b, hb, hcl, h3⟩ := h2 h0
    obtain rfl := (base_odd ho).1 hb
    exact ⟨hcl, (h3.resolve_right fun h => h.2 (own_mid _)).1⟩
  have eo : ∀ j, off (palette col) Ξ (lower v x j, col j) = (x j).2 - (Ξ + v - 1 / 2 - rr col j) := fun j => by
    unfold off row lower; simp only; ring
  refine ⟨fun j hj => ?_, fun j g hj hg h1 h2 => ?_⟩
  · obtain ⟨h1, h2⟩ := base j hj
    rw [eo] at h1 h2
    have := (abs_le.1 h1).1
    refine ⟨by linarith, ?_⟩
    by_cases h0 : (x j).2 - (Ξ + v - 1 / 2 - rr col j) = 0
    · linarith
    · linarith [(h2 h0).2]
  · have j0 : off (palette col) Ξ (lower v x j, col j) ≠ 0 := by rw [eo]; exact sub_ne_zero.2 h1
    have g0 : off (palette col) Ξ (lower v x g, col g) ≠ 0 := by rw [eo]; exact sub_ne_zero.2 h2
    have ec : col j = col g := h.2 _ (hS j hj) _ (hS g hg) (hF j hj) (hF g hg) j0 g0
    have a1 := ((base j hj).2 j0).1 _ (hS g hg) (hF g hg) ec.symm
    have a2 := ((base g hg).2 g0).1 _ (hS j hj) (hF j hj) ec
    change |(x j).1 - 0| ≤ |(x g).1 - 0| at a1
    change |(x g).1 - 0| ≤ |(x j).1 - 0| at a2
    rw [sub_zero, sub_zero] at a1 a2
    exact le_antisymm a1 a2

end states

/-! ## One *Look* of a follower -/

section states

variable {n m : ℕ} {x y x' y' s : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {z : ℝ × ℝ}
  {M M' Ξ : ℝ} {k : ℕ}

/-- What a last signal of the follower `i` says: it reads the level `M` and takes the rank `k` for its own. -/
structure LastSig (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) (z : ℝ × ℝ) (M : ℝ) (k : ℕ) : Prop where
  k1 : 1 ≤ k
  k2 : k ≤ (palette col).card
  side : z.1 = (x i).1
  own : M - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ M - k
  new : M - k - 1 / 4 ≤ z.2 ∧ z.2 ≤ M - k
  pat : Pat col x (fun j => j ≠ l ∧ j ≠ i) M
  pair : (x i).2 ≠ M - k → ∀ j, j ≠ l → j ≠ i → (x j).2 ≠ M - rr col j → |(x j).1| = |(x i).1|
  down : z.2 < (x i).2 → k = rr col l ∧ (∀ j, j ≠ l → j ≠ i → rr col j = k → |(x i).1| ≤ |(x j).1|) ∧
    (∀ j, j ≠ l → j ≠ i → (x j).2 ≠ M - rr col j → |(x j).1| = |(x i).1|) ∧
    ((x l).2 = M + 1 / 2 ∨ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≠ k ∧ (x l).2 = M - k₀)

/-- **One *Look* of a follower while the leader is on the middle column**: it stays, or it is a last signal. -/
theorem last_look (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 = 0) (hi : i ≠ l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hL : Look col x i z) : z = x i ∨ ∃ M k, LastSig col x l i z M k := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have stay : t = ((x i).1, 0) → partWay (x i) (t.1, t.2 + (x i).2) β = x i := fun h => by
    rw [h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact .inl (stay ht)
  · exact absurd (inn hi) hu
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd (inn hi) hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, -, hfo, -⟩, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- no signal from the column
    exfalso
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : j = l := SevenSpan.lead_one hn hc ⟨hb0, wide_of_near hnear⟩ hl
    exact (sig_facts ho (on_col hc (inn hi)) hfo k1 k2 Ξ).2.2.2.1 ((congrArg Prod.fst hsig).symm.trans h0)
  · exact .inl (stay ht)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  -- the last signal
  have hself : (((x i).1, (0 : ℝ)), c') ∈ insert (((x i).1, (0 : ℝ)), c') Q := Finset.mem_insert_self _ _
  have hot : ∀ {j}, j ≠ i → (lower (x i).2 x j, col j) ∈ insert (((x i).1, (0 : ℝ)), c') Q := fun hj =>
    Finset.mem_insert_of_mem (hQ.mem hj)
  have hOne := hR.1
  have hpat := pat_of ho (F := fun j => j ≠ l ∧ j ≠ i) (v := (x i).2) (fun j hj => hot hj.2) (fun j hj => (inn hj.1).foll) hOne
  obtain ⟨own1, own2⟩ := hOne.1.2.1 _ hself (inn hi).foll
  have eo : off (palette col) Ξ (((x i).1, (0 : ℝ)), c') = -(row Ξ (rk (palette col) c')) := by unfold off; simp only; ring
  rw [eo] at own1 own2
  have own3 : -(row Ξ (rk (palette col) c')) ≠ 0 → Closest n (insert (((x i).1, (0 : ℝ)), c') Q) (((x i).1, (0 : ℝ)), c') 0 ∧
      0 < row Ξ (rk (palette col) c') := fun h => by
    obtain ⟨b, hb, hcl, h3⟩ := own2 h
    obtain rfl := (base_odd ho).1 hb
    have := (h3.resolve_right fun h => h.2 (own_mid _)).1
    rw [eo] at this
    exact ⟨hcl, by linarith⟩
  have r0 : 0 ≤ row Ξ (rk (palette col) c') := by
    by_contra hneg
    rw [not_le] at hneg
    linarith [(own3 (by linarith)).2]
  have r1 : row Ξ (rk (palette col) c') ≤ 1 / 4 := by linarith [(abs_le.1 own1).1]
  have er : row Ξ (rk (palette col) c') = Ξ + (x i).2 - 1 / 2 - (rk (palette col) c' : ℕ) - (x i).2 := by unfold row; ring
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  -- a follower off its row in the pattern
  have offs' : ∀ j, j ≠ l → j ≠ i → (x j).2 ≠ Ξ + (x i).2 - 1 / 2 - rr col j →
      off (palette col) Ξ (lower (x i).2 x j, col j) ≠ 0 ∧ ∀ q ∈ insert (((x i).1, (0 : ℝ)), c') Q, Foll n q.1.1 → q.2 = col j →
        |(x j).1| ≤ |q.1.1| := fun j hj hji hne => by
    have h1 : off (palette col) Ξ (lower (x i).2 x j, col j) ≠ 0 := by
      have : off (palette col) Ξ (lower (x i).2 x j, col j) = (x j).2 - (Ξ + (x i).2 - 1 / 2 - rr col j) := by
        unfold off row lower; simp only; ring
      rw [this]; exact sub_ne_zero.2 hne
    refine ⟨h1, fun q hq hf hcq => ?_⟩
    obtain ⟨b, hb, hcl, -⟩ := (hOne.1.2.1 _ (hot hji) (inn hj).foll).2 h1
    obtain rfl := (base_odd ho).1 hb
    have := hcl q hq hf hcq
    rw [sub_zero, sub_zero] at this
    exact this
  have away : ∀ j, j ≠ l → j ≠ i → rr col j = rk (palette col) c' →
      Closest n (insert (((x i).1, (0 : ℝ)), c') Q) (((x i).1, (0 : ℝ)), c') 0 → |(x i).1| ≤ |(x j).1| := fun j hj hji hr hcl => by
    have := hcl _ (hot hji) (inn hj).foll (rk_inj (mem_palette col j) hc' hr)
    rw [sub_zero, sub_zero] at this
    exact this
  -- the two kinds of targets
  have t1 : t = ((x i).1, 0) ∨ t = ((x i).1, row Ξ (rk (palette col) c')) ∨
      (t = ((x i).1, row Ξ (rk (palette col) c') - 1 / 4) ∧ (∃ b, Needs n (palette col) (insert (((x i).1, (0 : ℝ)), c') Q) Ξ (x i).1 c' b) ∧
        Three.Settled n (palette col) (insert (((x i).1, (0 : ℝ)), c') Q) Ξ c') := by
    rcases hRep with ⟨h, -⟩ | ⟨-, ⟨hN, ⟨hSt, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ho h.1
    · exact .inr (.inr ⟨ht, hN.1, hSt⟩)
    · obtain ⟨⟨b, hN⟩, -⟩ := hN
      exact (hno ⟨b, hN, by rw [(base_odd ho).1 hN.1]; exact own_mid _⟩).elim
    · exact .inl ht
    · exact .inr (.inl ht)
  rcases t1 with ht | t1
  · exact .inl (stay ht)
  have t2 : t.1 = (x i).1 ∧ row Ξ (rk (palette col) c') - 1 / 4 ≤ t.2 ∧ t.2 ≤ row Ξ (rk (palette col) c') := by
    rcases t1 with ht | ⟨ht, -⟩ <;> rw [ht] <;> refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> linarith
  right
  refine ⟨Ξ + (x i).2 - 1 / 2, rk (palette col) c', rk_pos hc', rk_le _ _, ?_, ⟨by linarith, by linarith⟩, ?_, hpat, ?_, ?_⟩
  · unfold partWay; simp only; rw [t2.1]; ring
  · rw [ez]
    constructor
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 t2.2.1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 r1)]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 t2.2.2), mul_nonneg (sub_nonneg.2 b1) r0]
  · intro hne j hj hji hjo
    have h0' : -(row Ξ (rk (palette col) c')) ≠ 0 := fun h => hne (by linarith)
    obtain ⟨a1, a2⟩ := offs' j hj hji hjo
    have ec : col j = c' := hOne.2 _ (hot hji) _ hself (inn hj).foll (inn hi).foll a1 (by rw [eo]; exact h0')
    exact le_antisymm (a2 _ hself (inn hi).foll ec.symm) (away j hj hji (by rw [← ec]) (own3 h0').1)
  · intro hlt
    rw [ez] at hlt
    have tneg : t.2 < 0 := by
      by_contra h
      have := mul_nonneg b0 (not_lt.1 h)
      linarith
    rcases t1 with ht | ⟨-, ⟨b, hb, hcl, q, hq, q1, q2, q3⟩, hSt⟩
    · rw [ht] at tneg; exact absurd tneg (not_lt.2 r0)
    obtain rfl := (base_odd ho).1 hb
    have hql : q = (lower (x i).2 x l, col l) := by
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd q1 (foll_zero ho hn hc hl hi)
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        by_cases hj : j = l
        · rw [hj]
        · exact absurd q1 (foll_zero ho hn hc hl hj)
    subst hql
    have q2 : col l = c' := q2
    refine ⟨by rw [← q2], fun j hj hji hr => away j hj hji hr hcl, fun j hj hji hjo => ?_, ?_⟩
    · obtain ⟨a1, a2⟩ := offs' j hj hji hjo
      have ec : col j = c' := by
        by_contra hcj
        refine a1 ?_
        have := hSt.2 _ (hot hji) (inn hj).foll hcj
        unfold Right at this
        unfold off
        exact sub_eq_zero.2 this
      exact le_antisymm (a2 _ hself (inn hi).foll ec.symm) (away j hj hji (by rw [← ec]) hcl)
    · have near : Near (lower (x i).2 x l).1 0 := by
        show |(x l).1 - 0| < 1 / 3; rw [h0]; norm_num
      have q3 : (x l).2 - (x i).2 ≠ row Ξ (rk (palette col) c') := q3
      rcases (hSt.1 0 hb0 _ hq near).2 with h | ⟨k₀, a1, -, a2⟩
      · have h : (x l).2 - (x i).2 = Ξ := h
        left; linarith
      · have a2 : (x l).2 - (x i).2 = row Ξ k₀ := a2
        refine .inr ⟨k₀, a1, fun h => q3 (by rw [a2, h]), ?_⟩
        unfold row at a2; linarith

/-- **One *Look* of a follower while the leader is beside the middle column** (`SevenSpanOdd.call_look`), with the range of
the new target. -/
theorem call_look (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 ≠ 0) (hi : i ≠ l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hL : Look col x i z) :
    z = x i ∨ ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k ∧
      (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) ∧ row Ξ k ≤ (x i).2 ∧ (x i).2 ≤ Ξ ∧ z.1 = (x i).1 ∧ row Ξ k ≤ z.2 ∧ z.2 ≤ (x i).2 := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have stay : t = ((x i).1, 0) → partWay (x i) (t.1, t.2 + (x i).2) β = x i := fun h => by
    rw [h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact .inl (stay ht)
  · exact absurd (inn hi) hu
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd (inn hi) hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, -, hfo, hgood⟩, hr, h00, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨hno, -⟩⟩
  · right
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : j = l := SevenSpan.lead_one hn hc ⟨hb0, wide_of_near hnear⟩ hl
    have er : row (Ξ + (x i).2) k = row Ξ k + (x i).2 := by unfold row; ring
    refine ⟨Ξ + (x i).2, k, k1, k2, ?_, fun g hg hgi => ?_, by rw [er]; linarith, by linarith, ?_, ?_, ?_⟩
    · rw [sig_up]
      have hsig : lower (x i).2 x j = sig n (palette col).card 0 Ξ (x i).1 k := hsig
      rw [← hsig]
      exact Prod.ext rfl (by unfold lower; simp only; ring)
    · rcases hgood _ (hQ.mem hgi) (inn hg).foll (own_mid _) (fun h => hgi (same_col hc (inn hg) (inn hi)
          (by have h' := congrArg Prod.fst h; exact h'))) with h | h
      · have h : (x g).2 - (x i).2 = Ξ := h
        exact .inl (by linarith)
      · have h : (x g).2 - (x i).2 = row Ξ (rk (palette col) (col g)) := h
        refine .inr ?_
        unfold rowOf
        unfold row at h ⊢
        linarith
    · rw [ht]; unfold partWay; simp only; ring
    · rw [er, ht]; unfold partWay; simp only; nlinarith
    · rw [ht]; unfold partWay; simp only; nlinarith
  · exact .inl (stay ht)
  · exact .inl (stay ht)
  · exact absurd ⟨0, hb0, _, hQ.mem (Ne.symm hi), hl.2, h0⟩ hno

end states

/-! ## One *Look* of the leader -/

section states

variable {n m : ℕ} {x y x' y' s : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {z : ℝ × ℝ}
  {M M' Ξ : ℝ} {k : ℕ} {Q : GridView m}

/-- For odd `n` a pattern in the view of the leader is the reading. -/
theorem reads (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hQ : Sight (lower (x l).2 x) col l Q)
    (h : OnePattern n (palette col) Q Ξ) : Reading n (palette col) Q Ξ ∧ Legit n (palette col) Q Ξ := by
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have leg : Legit n (palette col) Q Ξ := fun q _ _ b hC q' hq' hN => by
    obtain ⟨j, hj, rfl⟩ := (hQ q').1 hq'
    exact absurd hN ((inn hj).foll b hC.1)
  refine ⟨⟨h, .inl leg, fun Ξ' h' _ => ?_⟩, leg⟩
  obtain ⟨i, hi, -⟩ := fourth hn l l l
  have p := fun {Ξ} (h : OnePattern n (palette col) Q Ξ) => (pat_of ho (F := fun j => j ≠ l) (v := (x l).2)
    (fun j hj => hQ.mem hj) (fun j hj => (inn hj).foll) h).mono (F' := fun j => j ≠ l ∧ j ≠ i) fun j hj => hj.1
  have := pat_one ho hn hc hl hi (p h) (p h')
  linarith

/-- In sound places the leader has a reading, or it can serve. -/
theorem no_fall (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (hQ : Sight (lower (x l).2 x) col l Q) {q₀ : (ℝ × ℝ) × Fin m}
    (h : InFinal n (palette col) (insert q₀ Q) Ξ ∨ ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q) :
    (∃ Ξ, Reading n (palette col) Q Ξ ∧ Legit n (palette col) Q Ξ) ∨
      ((¬ ∃ Ξ, Reading n (palette col) Q Ξ) ∧ ∃ Ξ, Servable n (palette col) Q Ξ) := by
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  obtain ⟨i, hi, -⟩ := fourth hn l l l
  have r0 : ∀ {q : (ℝ × ℝ) × Fin m}, Right (palette col) Ξ q → off (palette col) Ξ q = 0 := fun h => sub_eq_zero.2 h
  rcases h with ⟨h1, -⟩ | h
  · left
    refine ⟨Ξ, reads ho hn hc hl hQ ?_⟩
    have cl : ∀ q ∈ Q, Foll n q.1.1 → off (palette col) Ξ q ≠ 0 → Closest n (insert q₀ Q) q 0 ∧ Calls n (palette col) Q Ξ q 0 :=
      fun q hq hf h0 => by
        obtain ⟨b, -, -, -, -, hb, hC, h3⟩ := ((h1 q (Finset.mem_insert_of_mem hq) hf).2 h0).2.1
        obtain rfl := (base_odd ho).1 hb
        exact ⟨hC, hb, fun q' hq' => hC q' (Finset.mem_insert_of_mem hq'), h3⟩
    have lone : Lone n (palette col) Q Ξ := fun q hq q' hq' hf hf' h0 h0' =>
      (((h1 q (Finset.mem_insert_of_mem hq) hf).2 h0).1 q' (Finset.mem_insert_of_mem hq') hf' h0').symm
    refine ⟨⟨?_, fun q hq hf => ⟨(h1 q (Finset.mem_insert_of_mem hq) hf).1, fun h0 => ⟨0, (cl q hq hf h0).2⟩⟩,
      fun q hq q' hq' hf hf' b hC hC' => ?_⟩, lone⟩
    · obtain ⟨g, g1, -, -, g2⟩ := ex_two ho hn hc hl (F := fun j => off (palette col) Ξ (lower (x l).2 x j, col j) ≠ 0)
        (fun j g hj hg h1 h2 => by
          have ec := lone _ (hQ.mem hj) _ (hQ.mem hg) (inn hj).foll (inn hg).foll h1 h2
          have a1 := (cl _ (hQ.mem hj) (inn hj).foll h1).2.2.1 _ (hQ.mem hg) (inn hg).foll ec.symm
          have a2 := (cl _ (hQ.mem hg) (inn hg).foll h2).2.2.1 _ (hQ.mem hj) (inn hj).foll ec
          rw [sub_zero, sub_zero] at a1 a2
          exact le_antisymm a1 a2) hi hi (.inl rfl)
      exact ⟨_, hQ.mem g1, (inn g1).foll, sub_eq_zero.1 (not_not.1 g2)⟩
    · have ne : ∀ {q}, Calls n (palette col) Q Ξ q b → off (palette col) Ξ q ≠ 0 := fun h => by
        rcases h.2.2 with h | h
        · exact h.1.ne
        · exact h.1.ne'
      exact lone q hq q' hq' hf hf' (ne hC) (ne hC')
  · by_cases hR : ∃ Ξ, Reading n (palette col) Q Ξ
    · obtain ⟨Ξ', hR⟩ := hR
      exact .inl ⟨Ξ', reads ho hn hc hl hQ hR.1⟩
    by_cases ha : ∀ q ∈ Q, Foll n q.1.1 → Right (palette col) Ξ q
    · refine absurd ⟨Ξ, (reads ho hn hc hl hQ ⟨⟨⟨_, hQ.mem hi, (inn hi).foll, ha _ (hQ.mem hi) (inn hi).foll⟩, fun q hq hf => ?_,
        fun q hq q' _ hf _ b hC _ => ?_⟩, fun q hq _ _ hf _ h0 _ => absurd (r0 (ha q hq hf)) h0⟩).1⟩ hR
      · rw [r0 (ha q hq hf), abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
      · have := r0 (ha q hq hf)
        rcases hC.2.2 with h | h
        · exact absurd this h.1.ne
        · exact absurd this h.1.ne'
    · push Not at ha
      obtain ⟨q, hq, hf, hr⟩ := ha
      exact .inr ⟨hR, Ξ, h, q, hq, hf, hr⟩

/-- **The move of the leader in a sound view**, odd `n`: it stays, or it reads a pattern, or it serves. -/
theorem sound_step (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (hQ : Sight (lower (x l).2 x) col l Q) (hO : ¬ Outside 0 (x l).1) {q₀ : (ℝ × ℝ) × Fin m} {σ : ℝ} {t : ℝ × ℝ}
    (h : ∃ Ξ, InFinal n (palette col) (insert q₀ Q) Ξ ∨ ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q)
    (ht : Three.LeaderStep σ n (palette col) Q 0 (x l).1 t) :
    t = ((x l).1, 0) ∨ (∃ Ξ, OnePattern n (palette col) Q Ξ ∧ CallStep n (palette col) Q 0 (x l).1 Ξ t) ∨
      ∃ Ξ, Servable n (palette col) Q Ξ ∧
        Sel (Ready n (palette col) Q 0 (x l).1 Ξ) (SignalStep σ n (palette col) Q 0 (x l).1 Ξ t) (t = (0, Ξ)) := by
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (inn hj b hb)
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ht⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨⟨Ξ', b', hb', hne, -⟩, -⟩ | ⟨-, ⟨-, Ξ', hR, ht⟩ | ⟨h4, ⟨-, Ξ', hS, ht⟩ | ⟨h5, -⟩⟩⟩⟩⟩
  · exact .inl ht
  · exfalso
    rcases hB with hB | ⟨q, -, b', hb', hne, -⟩
    · exact hO hB
    · exact hne ((base_odd ho).1 hb')
  · exact absurd ((base_odd ho).1 hb') hne
  · exact .inr (.inl ⟨Ξ', hR.1.1, ht⟩)
  · exact .inr (.inr ⟨Ξ', hS, ht⟩)
  · exfalso
    obtain ⟨Ξ', h⟩ := h
    rcases no_fall ho hn hc hl hQ h with h | h
    · exact h4 h
    · exact h5 h

theorem gd_of (h : Good (palette col) Ξ (lower (x l).2 x j, col j)) :
    Gd col x (Ξ + (x l).2) j := by
  rcases h with h | h
  · have h : (x j).2 - (x l).2 = Ξ := h
    exact .inl (by linarith)
  · have h : (x j).2 - (x l).2 = row Ξ (rk (palette col) (col j)) := h
    refine .inr ?_
    rw [row_eq]; unfold row at h; linarith

theorem of_gd (h : Gd col x Ξ j) : Good (palette col) (Ξ - (x l).2) (lower (x l).2 x j, col j) := by
  rcases h with h | h
  · exact .inl (by show (x j).2 - (x l).2 = _; rw [h])
  · refine .inr ?_
    show (x j).2 - (x l).2 = row _ _
    rw [h, row_eq]; unfold row; ring

/-- What the leader sees when it can serve. -/
theorem serves (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (hQ : Sight (lower (x l).2 x) col l Q) (h : Servable n (palette col) Q Ξ) :
    (∀ j, j ≠ l → Gd col x (Ξ + (x l).2) j) ∧ ∃ j, j ≠ l ∧ (x j).2 ≠ rowOf col (Ξ + (x l).2) j := by
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  refine ⟨fun j hj => gd_of (h.1 _ (hQ.mem hj) (inn hj).foll), ?_⟩
  obtain ⟨q, hq, -, hr⟩ := h.2
  obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
  refine ⟨j, hj, fun h' => hr ?_⟩
  show (x j).2 - (x l).2 = row _ _
  rw [h', row_eq]; unfold row; ring

/-- **One *Look* of the leader on the middle column.** -/
theorem col_look (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 = 0)
    (hL : Look col x l z) :
    (z.1 = 0 ∧ z.2 ≤ (x l).2 ∧ (z.2 < (x l).2 → ∀ j, j ≠ l → (x l).2 - 3 / 4 ≤ (x j).2)) ∨ z.2 = (x l).2 ∨
      (z.1 = 0 ∧ ∃ M, Pat col x (fun j => j ≠ l) M) ∨
      ∃ Ξ, (∀ j, j ≠ l → Gd col x Ξ j) ∧ (∃ j, j ≠ l ∧ (x j).2 ≠ rowOf col Ξ j) ∧ (z.1 = 0 ∨ (x l).2 = Ξ) := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have e1 : (partWay (x l) (t.1, t.2 + (x l).2) β).1 = β * t.1 := by unfold partWay; simp only; rw [h0]; ring
  have e2 : (partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 + β * t.2 := by unfold partWay; simp only; ring
  rw [e1, e2]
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
  rcases hs with ⟨⟨c, -, hS⟩, hT⟩ | ⟨-, w, ⟨-, hmin⟩, hB⟩
  · have hO : ¬ Outside 0 (x l).1 := by unfold Outside; rw [ite_eq_left rfl, h0, abs_zero]; norm_num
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
    rcases sound_step ho hn hc hl hQ hO hgood hT with ht | ⟨Ξ, hP, ht⟩ | ⟨Ξ, hSv, ht⟩
    · right; left; rw [ht]; ring
    · right; right; left
      refine ⟨?_, _, pat_of ho (F := fun j => j ≠ l) (v := (x l).2) (fun j hj => hQ.mem hj) (fun j hj => (inn hj).foll) hP⟩
      rcases ht with ⟨-, ht⟩ | ⟨-, ⟨-, k, -, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ <;> rw [ht] <;> simp only
      · ring
      · ring
      · ring
      · rw [h0]; ring
    · right; right; right
      obtain ⟨s1, s2⟩ := serves ho hn hc hl hQ hSv
      refine ⟨_, s1, s2, ?_⟩
      rcases ht with ⟨hR, -⟩ | ⟨-, ht⟩
      · right
        have : (0 : ℝ) = Ξ := hR.1.2.2.2 h0
        rw [← this]; ring
      · left; rw [ht]; ring
  · -- the break
    have hw : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hmin _ (inner_tidy (hQ.mem hj) (inn hj)) (inn hj).foll
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    unfold BreakAt at hB
    rw [offs_mid, h0, abs_zero] at hB
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨hd, ⟨-, ht⟩ | ⟨hnd, ht⟩⟩⟩
    · norm_num at h
    · right; left; rw [ht]; ring
    · right; left; rw [ht]; ring
    · left
      rw [not_le] at hd
      rw [ht]
      refine ⟨by ring, by nlinarith, fun _ j hj => ?_⟩
      have : ¬ w + 3 / 4 < 0 := fun h => hnd ⟨by norm_num, h⟩
      linarith [hw j hj]

/-- **One *Look* of the leader beside the middle column**, with its new target in a service. -/
theorem off_look (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 ≠ 0)
    (hL : Look col x l z) :
    (∃ V, (∀ j, j ≠ l → (x j).2 = V) ∧ |(x l).1| ≤ 2 / 5 ∧ (x l).2 = V + |(x l).1| / 4) ∨
      (∃ h, WaitAt n (Finset.univ.image x) h) ∨
      (Near (x l).1 0 ∧ ∃ Ξ, Srv col x l Ξ ∧ (z = x l ∨ ((∀ j, j ≠ l → Gd col x Ξ j) ∧
        ((∃ M, Pat col x (fun j => j ≠ l) M ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) (0, M + 1 / 2) β) ∨
          ∃ Ξ', (∀ j, j ≠ l → Gd col x Ξ' j) ∧ ∃ j, j ≠ l ∧ (x j).2 ≠ rowOf col Ξ' j)))) ∨
      Out (x l) z (fun j => j ≠ l) x := by
  have hall := SevenSpanOdd.leader_look ho hn hc hl h0 hL
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW⟩, -⟩ | ⟨-, hs⟩⟩
  · obtain ⟨h1, h3, -⟩ := (SevenSpan.home_iff hA).1 hH
    have := h3 0 l hl
    rw [offs_mid] at this
    exact .inl ⟨H + (x l).2, fun j hj => by linarith [h1 j (inn hj)], this.1.2, by linarith [this.2]⟩
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW
    exact .inr (.inl ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩)
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨⟨c, -, hS⟩, hT⟩ | ⟨-, w, ⟨-, hmin⟩, hB⟩
  · -- sound places
    rcases hall with h | h | ⟨hN, Ξ, hSrv⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    swap
    · exact .inr (.inr (.inr h))
    refine .inr (.inr (.inl ⟨hN, Ξ, hSrv, ?_⟩))
    have hO : ¬ Outside 0 (x l).1 := (hS.1 0 hb0 _ (Finset.mem_insert_self _ _) hl.2).2
    have stay : t = ((x l).1, 0) → partWay (x l) (t.1, t.2 + (x l).2) β = x l := fun h => by
      rw [h]; exact SevenSpan.way_self (x l) β
    obtain ⟨-, -, -, -, hfs⟩ := hSrv
    by_cases hd : ∃ j, j ≠ l ∧ rowOf col Ξ j < (x j).2 ∧ (x j).2 < Ξ ∧ x l = signalFor col x 0 Ξ j
    · -- the signal is still to be obeyed
      left
      obtain ⟨j, hj, d1, d2, d3⟩ := hd
      have rj := rk_pos (mem_palette col j)
      have hLive : Two.Live n (palette col) Q 0 ((x l).1, 0) (Ξ - (x l).2) := by
        refine ⟨_, hQ.mem hj, rk (palette col) (col j), ⟨?_, rj, rk_le _ _, own_mid _, (inn hj).foll, fun q hq _ _ hne => ?_⟩, ?_, ?_⟩
        · have := sig_up (n := n) (palette col).card (Ξ - (x l).2) (x j).1 (x l).2 (rk (palette col) (col j))
          rw [sub_add_cancel] at this
          have d3 : x l = sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) (col j)) := d3
          rw [this] at d3
          refine Prod.ext (congrArg Prod.fst d3 :) ?_
          have := congrArg Prod.snd d3
          simp only at this
          show (0 : ℝ) = (sig n (palette col).card 0 (Ξ - (x l).2) (x j).1 (rk (palette col) (col j))).2
          linarith
        · obtain ⟨g, hg, rfl⟩ := (hQ q).1 hq
          rcases hfs g hg with h | h | ⟨-, -, h⟩
          · exact of_gd (.inl h)
          · exact of_gd (.inr h)
          · exfalso
            refine hne ?_
            have := (sig_dec ho (on_col hc (inn hg)) (inn hg).foll (on_col hc (inn hj)) (inn hj).foll
              (rk_pos (mem_palette col g)) (rk_le _ _) rj (rk_le _ _) (h.symm.trans d3)).1
            rw [same_col hc (inn hg) (inn hj) this]
        · show row _ _ < (x j).2 - (x l).2
          rw [row_eq] at d1; unfold row; linarith
        · show (x j).2 - (x l).2 ≤ _; linarith
      have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
        obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        exact absurd hw (inn hj b hb)
      unfold Three.LeaderStep at hT
      rw [hTq] at hT
      rcases hT with ⟨-, ht⟩ | ⟨hno, -⟩
      · exact stay ht
      · exact absurd ⟨_, hLive⟩ hno
    have gd : ∀ j, j ≠ l → Gd col x Ξ j := fun j hj => by
      rcases hfs j hj with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd ⟨j, hj, h⟩ hd
    rcases sound_step (q₀ := (((x l).1, (0 : ℝ)), c)) ho hn hc hl hQ hO ⟨Ξ - (x l).2, .inr fun q hq _ => by
        obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq; exact of_gd (gd j hj)⟩ hT with ht | ⟨Ξ', hP, ht⟩ | ⟨Ξ', hSv, -⟩
    · exact .inl (stay ht)
    · refine .inr ⟨gd, .inl ⟨_, pat_of ho (F := fun j => j ≠ l) (v := (x l).2) (fun j hj => hQ.mem hj)
        (fun j hj => (inn hj).foll) hP, β, b0, b1, ?_⟩⟩
      rcases ht with ⟨-, ht⟩ | ⟨h, -⟩
      · rw [ht, sub_add_cancel]
      · exact absurd (.inl h0) h
    · exact .inr ⟨gd, .inr ⟨_, serves ho hn hc hl hQ hSv⟩⟩
  · -- the break
    refine .inr (.inr (.inr ?_))
    have hw : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hmin _ (inner_tidy (hQ.mem hj) (inn hj)) (inn hj).foll
    have hout : outward σ 0 (x l).1 = Real.sign (x l).1 := by unfold outward; rw [ite_eq_left rfl, ite_eq_right h0]
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    unfold BreakAt at hB
    rw [hout, offs_mid] at hB
    have half : t = (0 + Real.sign (x l).1 / 2, 0) → Out (x l) (partWay (x l) (t.1, t.2 + (x l).2) β) (fun j => j ≠ l) x :=
      fun ht => by
        have := Out.sideways (F := fun j => j ≠ l) (s := x) h0 (ρ := 1 / 2) (by norm_num) b0 b1
        rw [mul_one_div] at this
        rw [ht]; exact this
    have stay : t = ((x l).1, 0) → Out (x l) (partWay (x l) (t.1, t.2 + (x l).2) β) (fun j => j ≠ l) x := fun ht => by
      rw [ht]
      have := SevenSpan.way_self (x l) β
      simp only
      rw [this]; exact Out.self h0
    rcases hB with ⟨-, ⟨-, l', -, ⟨b'', hb'', hne, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨hd, ⟨-, ht⟩ | ⟨hnd, ht⟩⟩⟩
    · exact absurd ((base_odd ho).1 hb'') hne
    · exact stay ht
    · exact half ht
    · rw [ht]; exact Out.sideways h0 le_rfl b0 b1
    · exact half ht
    · rw [not_le] at hd
      have e1 : (partWay (x l) (t.1, t.2 + (x l).2) β).1 = (x l).1 := by rw [ht]; unfold partWay; simp only; ring
      have e2 : (partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 + β * (w - 2 * (palette col).card - 2) := by
        rw [ht]; unfold partWay; simp only; ring
      refine ⟨by rw [e1]; have := sq_pos_of_ne_zero h0; nlinarith, fun hlt => ⟨by rw [e1], ?_, fun _ j hj => ?_⟩, fun h => by rwa [e1]⟩
      · rw [e2]; nlinarith
      · have : ¬ w + 3 / 4 < 0 := fun h => hnd ⟨hlt, h⟩
        linarith [hw j hj]

end states

/-! ## Clean states and signals -/

section states

variable {n m : ℕ} {x y x' y' s : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {z : ℝ × ℝ}
  {M M' Ξ L : ℝ} {k : ℕ}

/-- **An idle state with the leader exactly on `(0, Ξ)` and every follower on `Ξ` or on its row is clean.** -/
theorem clean_mid (ho : Odd n) (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {α c : ℝ}
    {p g : Fin n → P} (hFr : Framed α c p g) (hg : shape n α c g = shape n α c p) (hl : Leads (shape n α c p) 0 l)
    (h0 : (shape n α c p l).1 = 0) (hv : (shape n α c p l).2 = Ξ) (h : ∀ j, j ≠ l → Gd col (shape n α c p) Ξ j) :
    Clean α c p g col := by
  obtain ⟨-, e, he⟩ := id hFr
  have hc : ∀ j, FCol n (e j) (shape n α c p j).1 := fun j => (he j).1
  have inn : ∀ {j}, j ≠ l → Foll n (shape n α c p j).1 := fun hj => ((foll_iff ho hn hc hl).2 hj).foll
  have ld : ∀ {b l'}, Leads (shape n α c p) b l' → b = 0 ∧ l' = l := fun {b l'} hb => by
    obtain rfl := (base_odd ho).1 hb.1
    exact ⟨rfl, SevenSpan.lead_one hn hc hb hl⟩
  have hN : Near (shape n α c p l).1 0 := by unfold Near; rw [h0]; norm_num
  refine (Six.Service.clean_iff hn h2 htw).2 ⟨hFr, fun b l' hb => ?_, Ξ, .inl ?_, fun b l' hb hno _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := ld hb; exact hN
  · rw [hg]
    obtain ⟨q, hq, -⟩ := fourth hn l l l
    have ht : ∀ f, shape n α c p l = onWay 0 Ξ (signalFor col (shape n α c p) 0 Ξ f) 0 := fun f => by
      rw [onWay_zero]; exact Prod.ext h0 hv
    have nl : ∀ {f}, Foll n (shape n α c p f).1 → f ≠ l := fun hf h' => hf 0 hl.1 (h' ▸ hN)
    have hT := team_of (col := col) hn h2 htw hc (fun b l' hb => by obtain ⟨rfl, rfl⟩ := ld hb; exact hN)
    have ord : OrdAt col (shape n α c p) 0 Ξ (shape n α c p l) := fun f hf _ t' h0' h1' e' => by
      obtain ⟨h', -⟩ := ray_one hT hl.1 hf (own_mid _) (inn hq) (own_mid _) h0' h1' le_rfl zero_le_one (e'.symm.trans (ht q))
      exact absurd h' h0'.ne'
    refine ⟨⟨?_, fun f hf => ⟨rfl, .inl ⟨rfl, h f (nl hf)⟩⟩, fun b l' hb => ?_⟩, fun b l' hb => by
      obtain ⟨rfl, rfl⟩ := ld hb; exact ⟨ord, ord⟩⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := two_ranks h2 htw l
      exact ⟨a, b, inn ha, inn hb, fun h' => hab (by unfold rr; rw [h'])⟩
    · obtain ⟨rfl, rfl⟩ := ld hb
      exact ⟨q, inn hq, own_mid _, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, ht q, ht q, fun h => absurd h (lt_irrefl _),
        fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨rfl, rfl⟩ := ld hb
    obtain ⟨j, a, b⟩ := htw l'
    exact absurd b (hno j (inn a))

/-- A signal point is on the side of its follower. -/
theorem sig_side (ho : Odd n) {u : ℝ} (hu : OnCol n u) (hf : Foll n u) {κ : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ κ) (Ξ : ℝ) :
    0 < (sig n κ 0 Ξ u k).1 * u := by
  obtain ⟨i, s, hi, hi2, hs, rfl⟩ := col_offset ((base_odd ho).2 rfl) hu (own_mid u) hf
  rw [sig_eval n κ 0 Ξ k hi hs]
  obtain ⟨t0, t1⟩ := theta_mem hi hi2 k1 k2
  have c0 : 0 < Real.cos (theta n κ i k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have := mul_pos c0 hi'
  rcases hs with rfl | rfl <;> simp only <;> nlinarith

/-! ## One state before the first clean state and the first complete break -/

/-- What is known in one state of a run with the leader `l`. -/
structure Ctx (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) : Prop where
  ho : Odd n
  hn : 5 ≤ n
  h2 : ∃ i j, col i ≠ col j
  tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i
  hc : ∀ j, FCol n (e j) (x j).1
  hl : Leads x 0 l
  nw : ¬ ∃ h, WaitAt n (Finset.univ.image x) h
  ns : y = x → (x l).1 ≠ 0 → Near (x l).1 0 → ∀ Ξ, ¬ Srv col x l Ξ
  nm : y = x → (x l).1 = 0 → ∀ Ξ, (x l).2 = Ξ → ¬ ∀ j, j ≠ l → Gd col x Ξ j

namespace Ctx

variable (C : Ctx col x y e l)
include C

theorem inn (hj : j ≠ l) : Inner n (x j).1 := (foll_iff C.ho C.hn C.hc C.hl).2 hj

theorem onc (hj : j ≠ l) : OnCol n (x j).1 := on_col C.hc (C.inn hj)

theorem fol (hj : j ≠ l) : Foll n (x j).1 := (C.inn hj).foll

omit C in
theorem idle (h : ∀ j, j ≠ l → y j = x j) (h' : y l = x l) : y = x := funext fun j => by
  by_cases hj : j = l
  · rw [hj]; exact h'
  · exact h j hj

/-- **The leader is beside the middle column and all followers have the height `V`**: homecoming, or a complete break. -/
theorem home {V : ℝ} (hy : y = x) (h0 : (x l).1 ≠ 0) (v1 : ∀ j, j ≠ l → (x j).2 = V) (v2 : |(x l).1| ≤ 2 / 5)
    (v3 : (x l).2 = V + |(x l).1| / 4) (hy' : ∀ j, j ≠ l → y' j = y j) (hK : Look col x l (y' l)) : Calm V x y' := by
  have hB : Back V x y := by
    rw [hy]
    refine ⟨fun f hf => ?_, fun b l' hb => ?_⟩
    · have := v1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf); exact ⟨this, this⟩
    · obtain rfl := (base_odd C.ho).1 hb.1
      obtain rfl := SevenSpan.lead_one C.hn C.hc hb C.hl
      rw [offs_mid]
      exact ⟨1, zero_le_one, le_rfl, ⟨abs_nonneg _, v2⟩, v3, by ring, by rw [one_mul]; exact v3⟩
  exact (SevenSpan.back_look C.hn C.hc hB (congrFun hy l) hy' hK ⟨0, l, C.hl, h0⟩).1

/-- **The first call** in a state with idle followers. -/
theorem called (idle : ∀ j, j ≠ l → y j = x j) (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (hO : Out (x l) (y l) (fun j => j ≠ l ∧ j ≠ i) x)
    (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hX : x l = sig n (palette col).card 0 Ξ (x i).1 k)
    (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (r1 : row Ξ k ≤ (x i).2) (r2 : (x i).2 ≤ Ξ) (hy : ∀ j, j ≠ i → y' j = y j) :
    Called1 col x y' x l i Ξ k (x l) := by
  have hyl : y' l = y l := hy l (Ne.symm hi)
  have hfa := sig_facts C.ho (C.onc hi) (C.fol hi) k1 k2 Ξ
  rw [← hX] at hfa
  obtain ⟨p1, p2, p3, p4, p5⟩ := hfa
  refine ⟨hi, k1, k2, hX, fun j hj hji => ⟨⟨rfl, by rw [hy j hji, idle j hj]⟩, hG j hj hji⟩, by rw [hyl]; exact hO, ?_, le_rfl,
    fun _ => le_rfl, fun j hj hji hne hlt => ⟨rfl, ?_⟩, fun hz => ?_⟩
  · have := sq_pos_of_ne_zero h0; nlinarith
  · rw [hyl]
    obtain ⟨-, n2, n3⟩ := hO.near hlt
    refine le_antisymm n2 (not_lt.1 fun hz => ?_)
    have n4 := n3 hz j ⟨hj, hji⟩
    have hr := rr_one col j
    have g := (hG j hj hji).resolve_left hne
    rw [g, row_eq] at n4
    linarith
  · rintro ⟨hk, hnear⟩
    have hyx := Ctx.idle idle (hyl.symm.trans hz)
    have hX' : x l = signalFor col x 0 Ξ i := by unfold signalFor; rw [← hk]; exact hX
    have hr' : rowOf col Ξ i ≤ (x i).2 := by unfold rowOf; rw [← hk]; exact r1
    refine C.ns hyx h0 (by unfold Near; rwa [sub_zero]) Ξ ⟨i, hi, ⟨1, zero_le_one, le_rfl, by rw [onWay_one]; exact hX'⟩,
      fun j hj hlt => ?_, fun j hj => ?_⟩
    · exact hnear j hj (fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt) hlt
    · by_cases hji : j = i
      · rw [hji]
        rcases r2.lt_or_eq with a2 | a2
        · rcases hr'.lt_or_eq with a1 | a1
          · exact .inr (.inr ⟨a1, a2, hX'⟩)
          · exact .inr (.inl a1.symm)
        · exact .inl a2
      · exact (hG j hj hji).imp_right .inl

end Ctx

/-- Every robot is at its place or on its way. -/
def Mv (x y x' : Fin n → ℝ × ℝ) : Prop := ∀ j, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ x' j = partWay (x j) (y j) β

theorem ev_cases (h : Event col x y x' y') :
    (y' = y ∧ Mv x y x') ∨ ∃ i, y i = x i ∧ x' = x ∧ (∀ j, j ≠ i → y' j = y j) ∧ Look col x i (y' i) := by
  have self : ∀ j, x j = partWay (x j) (y j) 0 := fun j => by unfold partWay; ext <;> simp
  rcases h with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hx, hj, rfl⟩ | h
  · exact .inl ⟨rfl, fun j => ⟨0, le_rfl, zero_le_one, self j⟩⟩
  · refine .inl ⟨rfl, fun j => ?_⟩
    by_cases h : j = i
    · subst h; exact ⟨β, b0, b1, hx⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [hj j h]; exact self j⟩
  · exact .inr h

namespace Mv

variable (h : Mv x y x')
include h

theorem fix (hj : y j = x j) : x' j = x j := by
  obtain ⟨β, -, -, e⟩ := h j
  rw [e, hj]; exact mix_self _ _

theorem ge {b : ℝ} (h1 : b ≤ (x j).2) (h2 : b ≤ (y j).2) : b ≤ (x' j).2 := by
  obtain ⟨β, b0, b1, e⟩ := h j
  have : (x' j).2 = (x j).2 + β * ((y j).2 - (x j).2) := by rw [e]; rfl
  rw [this]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]

theorem le {b : ℝ} (h1 : (x j).2 ≤ b) (h2 : (y j).2 ≤ b) : (x' j).2 ≤ b := by
  obtain ⟨β, b0, b1, e⟩ := h j
  have : (x' j).2 = (x j).2 + β * ((y j).2 - (x j).2) := by rw [e]; rfl
  rw [this]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]

theorem lt (hlt : (y j).2 < (x' j).2) : (y j).2 < (x j).2 :=
  not_le.1 fun h' => absurd (h.le h' le_rfl) (not_le.2 hlt)

end Mv

/-- From the middle column straight sideways. -/
theorem out_of_col {F : Fin n → Prop} {b c : ℝ × ℝ} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h0 : b.1 = 0) (h2 : c.2 = b.2)
    (h : (partWay b c β).1 ≠ 0) : Out (partWay b c β) c F s := by
  have e1 : (partWay b c β).1 = β * c.1 := by unfold partWay; simp only; rw [h0]; ring
  have e2 : (partWay b c β).2 = b.2 := by unfold partWay; simp only; rw [h2]; ring
  have c0 : c.1 ≠ 0 := fun h' => h (by rw [e1, h', mul_zero])
  have p0 : 0 < β := lt_of_le_of_ne b0 fun h' => h (by rw [e1, ← h', zero_mul])
  have hle : |(partWay b c β).1| ≤ |c.1| := by
    rw [e1, abs_mul, abs_of_pos p0]; nlinarith [abs_nonneg c.1]
  refine ⟨by rw [e1]; have := mul_pos p0 (sq_pos_of_ne_zero c0); nlinarith, fun _ => ⟨hle, by rw [e2, h2], fun h' => ?_⟩,
    fun h' => h'.trans hle⟩
  rw [e2, h2] at h'; exact absurd h' (lt_irrefl _)

/-! ## The followers near the rows of a level -/

/-- **The followers of `F` and their targets are on their rows for the level `M`**, up to `1/4` below; those that are not
exactly there are equally far out. -/
structure Fl (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (F : Fin n → Prop) (L M : ℝ) : Prop where
  xr : ∀ j, F j → M - rr col j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ M - rr col j
  yr : ∀ j, F j → M - rr col j - 1 / 4 ≤ (y j).2 ∧ (y j).2 ≤ M - rr col j
  lo : ∀ j, F j → L ≤ M - rr col j
  y1 : ∀ j, F j → (y j).1 = (x j).1
  pair : ∀ j g, F j → F g → ((x j).2 ≠ M - rr col j ∨ (y j).2 ≠ M - rr col j) →
    ((x g).2 ≠ M - rr col g ∨ (y g).2 ≠ M - rr col g) → |(x j).1| = |(x g).1|

namespace Fl

variable {F F' : Fin n → Prop} (h : Fl col x y F L M)
include h

theorem pat : Pat col x F M := ⟨h.xr, fun j g hj hg h1 h2 => h.pair j g hj hg (.inl h1) (.inl h2)⟩

theorem low (hj : F j) : L - 1 / 4 ≤ (x j).2 := by linarith [(h.xr j hj).1, h.lo j hj]

theorem mono (hF : ∀ j, F' j → F j) : Fl col x y F' L M :=
  ⟨fun j hj => h.xr j (hF j hj), fun j hj => h.yr j (hF j hj), fun j hj => h.lo j (hF j hj), fun j hj => h.y1 j (hF j hj),
    fun j g hj hg => h.pair j g (hF j hj) (hF g hg)⟩

theorem look (hy : ∀ j, F j → y' j = y j) : Fl col x y' F L M :=
  ⟨h.xr, fun j hj => by rw [hy j hj]; exact h.yr j hj, h.lo, fun j hj => by rw [hy j hj]; exact h.y1 j hj,
    fun j g hj hg => by rw [hy j hj, hy g hg]; exact h.pair j g hj hg⟩

theorem mv (hm : Mv x y x') (h1 : ∀ j, F j → (x' j).1 = (x j).1) : Fl col x' y F L M := by
  have key : ∀ j, F j → ((x' j).2 ≠ M - rr col j ∨ (y j).2 ≠ M - rr col j) →
      ((x j).2 ≠ M - rr col j ∨ (y j).2 ≠ M - rr col j) := fun j _ ho => by
    by_contra hno
    push Not at hno
    exact ho.elim (fun h' => h' (le_antisymm (hm.le hno.1.le hno.2.le) (hm.ge hno.1.ge hno.2.ge))) fun h' => h' hno.2
  exact ⟨fun j hj => ⟨hm.ge (h.xr j hj).1 (h.yr j hj).1, hm.le (h.xr j hj).2 (h.yr j hj).2⟩, h.yr, h.lo,
    fun j hj => by rw [h1 j hj]; exact h.y1 j hj,
    fun j g hj hg a b => by rw [h1 j hj, h1 g hg]; exact h.pair j g hj hg (key j hj a) (key g hg b)⟩

end Fl

/-- **After the first call, or after the leader has left the column without a pattern**, the state is one of `SevenSpanOdd`. -/
def Tail (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L : ℝ) : Prop :=
  ∃ s', (∀ j, j ≠ l → (x j).1 = (s' j).1) ∧ (∀ j, j ≠ l → L - 1 / 4 ≤ (s' j).2) ∧ Inv col x y s' l (L - 1 / 4)

theorem Tail.of_call (hL : ∀ j, j ≠ l → L - 1 / 4 ≤ (x j).2) (h : Called1 col x y x l i Ξ k (x l)) : Tail col x y l L :=
  ⟨x, fun _ _ => rfl, hL, .inr (.inr ⟨i, Ξ, k, _, h⟩)⟩

theorem Tail.of_calm (hL : ∀ j, j ≠ l → L - 1 / 4 ≤ (x j).2) {V : ℝ} (hV : L - 1 / 4 ≤ V) (h : Calm V x y) : Tail col x y l L :=
  ⟨x, fun _ _ => rfl, hL, .inl ⟨V, hV, h⟩⟩

end states

/-! ## A call under the highest level for a wrong rank -/

section states

variable {n m : ℕ} {x y x' y' s : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {z : ℝ × ℝ}
  {M M' Ξ L : ℝ} {k : ℕ}

/-- **The follower `i` has been called under `M + 1/2` for a rank `k` that is not its own**: the others stay near their rows, and
the leader is beyond the signal point. -/
structure Cl (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L : ℝ) (i : Fin n) (k : ℕ) (M : ℝ) : Prop where
  il : i ≠ l
  k1 : 1 ≤ k
  k2 : k ≤ (palette col).card
  ne : k ≠ rr col i
  fl : Fl col x y (fun j => j ≠ l ∧ j ≠ i) L M
  yi : (y i).1 = (x i).1
  out : Out (x l) (y l) (fun _ => False) x
  side : 0 < (sig n (palette col).card 0 (M + 1 / 2) (x i).1 k).1 * (x l).1
  far : |(sig n (palette col).card 0 (M + 1 / 2) (x i).1 k).1| ≤ |(x l).1|
  lev : |(x l).1| < 2 / 5 → (x l).2 = (sig n (palette col).card 0 (M + 1 / 2) (x i).1 k).2 ∧
    (y l).2 = (sig n (palette col).card 0 (M + 1 / 2) (x i).1 k).2

namespace Cl

/-- The leader is in the disc of `1/3` about `(0, Ξ)`: then it is on the signal point of the call. -/
theorem disc (h : Cl col x y l L i k M) (C : Ctx col x y e l) (hd : (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ 1 / 9) (hle : (x l).2 ≤ Ξ)
    (hge : (x g).2 = M - rr col g) (hg : Gd col x Ξ g) :
    Ξ = M + 1 / 2 ∧ x l = sig n (palette col).card 0 (M + 1 / 2) (x i).1 k := by
  obtain ⟨p1, p2, p3, -, -⟩ := sig_facts C.ho (C.onc h.il) (C.fol h.il) h.k1 h.k2 (M + 1 / 2)
  have hu : |(x l).1| < 2 / 5 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg ((x l).2 - Ξ)]
  have hv := (h.lev hu).1
  rcases gd_exact hge hg with rfl | rfl
  · exact ⟨rfl, SevenSpanOdd.pt_eq p1 hd p2 hv.le h.far h.side⟩
  · have := rr_one col g
    linarith

/-- A robot on the side of the leader leaves an exact follower beside itself and `i`. -/
theorem exact' (h : Cl col x y l L i k M) (C : Ctx col x y e l) (hj : j ≠ l) (hs : 0 < (x l).1 * (x j).1) :
    ∃ g, g ≠ l ∧ g ≠ i ∧ g ≠ j ∧ (x g).2 = M - rr col g := by
  have h1 := sig_side C.ho (C.onc h.il) (C.fol h.il) h.k1 h.k2 (M + 1 / 2)
  have h2 := h.side
  have h3 : 0 < (x i).1 * (x j).1 := by
    rcases mul_pos_iff.1 h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases mul_pos_iff.1 h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases mul_pos_iff.1 hs with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> first | linarith | exact mul_pos a2 c2 | exact mul_pos_of_neg_of_neg a2 c2
  obtain ⟨g, g1, g2, g3, g4⟩ := ex_two C.ho C.hn C.hc C.hl (F := fun j => (j ≠ l ∧ j ≠ i) ∧ (x j).2 ≠ M - rr col j)
    (fun j g _ _ h1 h2 => h.fl.pat.2 j g h1.1 h2.1 h1.2 h2.2) h.il hj (.inr h3)
  exact ⟨g, g1, g2, g3, by_contra fun h' => g4 ⟨⟨g1, g2⟩, h'⟩⟩

theorem step (h : Cl col x y l L i k M) (C : Ctx col x y e l) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1)
    (hE : Event col x y x' y') : Cl col x' y' l L i k M := by
  have h0 : (x l).1 ≠ 0 := right_ne_zero_of_mul h.side.ne'
  obtain ⟨p1, p2, p3, p4, p5⟩ := sig_facts C.ho (C.onc h.il) (C.fol h.il) h.k1 h.k2 (M + 1 / 2)
  rcases ev_cases hE with ⟨rfl, hm⟩ | ⟨g, hg, rfl, hy, hK⟩
  · obtain ⟨β, b0, b1, hx⟩ := hm l
    have hw := h.out.way b0 b1
    rw [← hx] at hw
    refine ⟨h.il, h.k1, h.k2, h.ne, h.fl.mv hm fun j hj => hab j hj.1, by rw [hab i h.il]; exact h.yi,
      by rw [hx]; exact (h.out.move b0 b1).mono fun _ hf => hf.elim, ?_, ?_, ?_⟩ <;> rw [hab i h.il]
    · have p1 := h.side
      have p2 := (SevenSpanOdd.mix_abs h.out.side b0 b1).2
      have e1 : (x' l).1 = (x l).1 + β * ((y' l).1 - (x l).1) := by rw [hx]; rfl
      have p3 := h.out.side
      rw [← e1] at p2
      rcases mul_pos_iff.1 p1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases mul_pos_iff.1 p2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        rcases mul_pos_iff.1 p3 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> first | linarith | exact mul_pos a1 b1 | exact mul_pos_of_neg_of_neg a1 b1
    · by_cases hlt : |(x' l).1| < 2 / 5
      · exact h.far.trans (hw.1 hlt).2.1
      · linarith [not_lt.1 hlt]
    · intro hlt
      obtain ⟨l1, l2⟩ := h.lev (hw.1 hlt).1
      exact ⟨le_antisymm (hm.le l1.le l2.le) (hm.ge l1.ge l2.ge), l2⟩
  by_cases hgl : g = l
  · -- the leader
    subst hgl
    have hO : Out (x' g) (y' g) (fun j => j ≠ g) x' := by
      rcases SevenSpanOdd.leader_look C.ho C.hn C.hc C.hl h0 hK with ⟨V, v1, v2, v3⟩ | hw | ⟨hN, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩ | hO
      · exfalso
        obtain ⟨j, hj, hji, -⟩ := fourth C.hn g i i
        have hr := rr_one col j
        rcases v2.lt_or_eq with hlt | heq
        · have := (h.lev hlt).1
          have := v1 j hj
          have := (h.fl.xr j ⟨hj, hji⟩).2
          linarith
        · refine C.nw ⟨V + 1 / 10, (SevenSpan.wait_iff (SevenSpan.image_iff x')).2 ⟨fun b l' hb => ?_, fun f hf => ?_⟩⟩
          · obtain rfl := (base_odd C.ho).1 hb.1
            obtain rfl := SevenSpan.lead_one C.hn C.hc hb C.hl
            rw [offs_mid]
            exact ⟨heq, by rw [v3, heq]; norm_num⟩
          · rw [v1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)]; linarith
      · exact absurd hw C.nw
      · exfalso
        have rq := rk_pos (mem_palette col q)
        have sq := sig_facts C.ho (C.onc hq) (C.fol hq) rq (rk_le (palette col) (col q)) Ξ
        obtain ⟨S, hSS⟩ : ∃ S, S = signalFor col x' 0 Ξ q := ⟨_, rfl⟩
        change (signalFor col x' 0 Ξ q).1 ^ 2 + ((signalFor col x' 0 Ξ q).2 - Ξ) ^ 2 = 1 / 9 ∧
          (signalFor col x' 0 Ξ q).2 < Ξ ∧ _ at sq
        rw [← hSS] at sq ht
        have e1 : (x' g).1 = t * S.1 := by rw [ht]; unfold onWay; simp only; ring
        have e2 : (x' g).2 - Ξ = t * (S.2 - Ξ) := by rw [ht]; unfold onWay; simp only; ring
        have hdisc : (x' g).1 ^ 2 + ((x' g).2 - Ξ) ^ 2 = t ^ 2 / 9 := by
          rw [e1, e2]; linear_combination t ^ 2 * sq.1
        have good : ∃ f, f ≠ g ∧ (x' f).2 = M - rr col f ∧ Gd col x' Ξ f := by
          by_cases hb : ∃ j, j ≠ g ∧ x' g = signalFor col x' 0 Ξ j
          · obtain ⟨j, hj, hj'⟩ := hb
            have sj := sig_side C.ho (C.onc hj) (C.fol hj) (rk_pos (mem_palette col j)) (rk_le (palette col) (col j)) Ξ
            have ej : (sig n (palette col).card 0 Ξ (x' j).1 (rk (palette col) (col j))).1 = (x' g).1 := (congrArg Prod.fst hj').symm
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
      · exact hO
    refine ⟨h.il, h.k1, h.k2, h.ne, h.fl.look fun j hj => hy j hj.1, by rw [hy i h.il]; exact h.yi,
      hO.mono fun _ hf => hf.elim, h.side, h.far, fun hlt => ?_⟩
    obtain ⟨l1, -⟩ := h.lev hlt
    obtain ⟨-, n2, n3⟩ := hO.near hlt
    refine ⟨l1, le_antisymm (n2.trans l1.le) (not_lt.1 fun hz => ?_)⟩
    obtain ⟨j, hj, hji, -⟩ := fourth C.hn g i i
    have hr := rr_one col j
    have := n3 (hz.trans_eq l1.symm) j hj
    have := (h.fl.xr j ⟨hj, hji⟩).2
    linarith
  · -- a follower
    have hyl : y' l = y l := hy l (Ne.symm hgl)
    have hlook := call_look C.ho C.hn C.hc C.hl h0 hgl C.nw hK
    have hy1 : ∀ j, j ≠ g → (y' j).1 = (y j).1 := fun j hj => by rw [hy j hj]
    refine ⟨h.il, h.k1, h.k2, h.ne, ?_, ?_, by rw [hyl]; exact h.out, h.side, h.far, by rw [hyl]; exact h.lev⟩
    · refine h.fl.look fun j hj => ?_
      by_cases hjg : j = g
      swap
      · exact hy j hjg
      subst hjg
      rcases hlook with hz | ⟨Ξ, k', k1, k2, hX, hG, -⟩
      · rw [hz, hg]
      · exfalso
        obtain ⟨q1, q2, -⟩ := sig_facts C.ho (C.onc hgl) (C.fol hgl) k1 k2 Ξ
        have sj := sig_side C.ho (C.onc hgl) (C.fol hgl) k1 k2 Ξ
        rw [← hX] at q1 q2 sj
        obtain ⟨f, f1, -, f2, f3⟩ := h.exact' C hgl sj
        obtain ⟨-, hXP⟩ := h.disc C q1.le q2.le f3 (hG f f1 f2)
        exact hj.2 (same_col C.hc (C.inn hgl) (C.inn h.il)
          (sig_dec C.ho (C.onc hgl) (C.fol hgl) (C.onc h.il) (C.fol h.il) k1 k2 h.k1 h.k2 (hX.symm.trans hXP)).1)
    · by_cases hig : i = g
      · subst hig
        rcases hlook with hz | ⟨Ξ, k', -, -, -, -, -, -, hz, -⟩
        · rw [hz]
        · exact hz
      · rw [hy i hig]; exact h.yi

end Cl

end states

/-! ## A last signal for a wrong rank -/

section states

variable {n m : ℕ} {x y x' y' s : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {z : ℝ × ℝ}
  {M M' Ξ L : ℝ} {k : ℕ}

theorem nat_gap {p q : ℕ} (h1 : (p : ℝ) ≤ q + 3 / 4) (h2 : (q : ℝ) + 1 / 4 ≤ p) : False := by
  have b : q < p := by
    have : (q : ℝ) < p := by linarith
    exact_mod_cast this
  have : (q : ℝ) + 1 ≤ p := by exact_mod_cast b
  linarith

/-- Two followers beside `i` and `j`. -/
theorem two_more (hn : 5 ≤ n) (l i j : Fin n) : ∃ g f, g ≠ l ∧ g ≠ i ∧ g ≠ j ∧ f ≠ l ∧ f ≠ i ∧ f ≠ j ∧ g ≠ f := by
  have h : (({l, i, j} : Finset (Fin n))).card ≤ 3 := Finset.card_le_three
  have h1 : 1 < (({l, i, j} : Finset (Fin n))ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨g, hg, f, hf, hgf⟩ := Finset.one_lt_card.1 h1
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hg hf
  exact ⟨g, f, hg.1, hg.2.1, hg.2.2, hf.1, hf.2.1, hf.2.2, hgf⟩

/-- All robots but `i` cannot have one colour without `i`. -/
theorem no_twin (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h : ∀ j, j ≠ l → j ≠ i → rr col j = k) (hl : k = rr col l)
    (hi : k ≠ rr col i) : False := by
  obtain ⟨j, hj, e⟩ := tw i
  have ej : rr col j = rr col i := by unfold rr; rw [e]
  by_cases h' : j = l
  · subst h'; exact hi (hl.trans ej)
  · exact hi ((h j h' hj).symm.trans ej)

/-- **All followers good, one of them near the row of a wrong rank `k`**: they all have the height `M - k`, and all others have
the rank `k`. -/
theorem wrong_good (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hi : i ≠ l)
    (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) (h1 : M - k - 1 / 4 ≤ (x i).2) (h2 : (x i).2 ≤ M - k) (ne : k ≠ rr col i)
    (hg : ∀ j, j ≠ l → Gd col x Ξ j) : (x i).2 = M - k ∧ ∀ j, j ≠ l → j ≠ i → rr col j = k := by
  obtain ⟨g, g1, g2, g3⟩ := h.exact ho hn hc hl hi
  rcases gd_exact g3 (hg g g1) with rfl | rfl
  · exact absurd (gd_high h1 h2 (hg i hi)).1 ne
  · obtain ⟨a1, a2⟩ := gd_low h1 h2 (hg i hi)
    exact ⟨a2, fun j hj hji => (gd_low (h.1 j ⟨hj, hji⟩).1 (h.1 j ⟨hj, hji⟩).2 (hg j hj)).1.trans a1.symm⟩

/-- No pattern of all followers has `i` near the row of a wrong rank. -/
theorem wrong_pat (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hi : i ≠ l)
    (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) (h1 : M - k - 1 / 4 ≤ (x i).2) (h2 : (x i).2 ≤ M - k) (ne : k ≠ rr col i)
    (h' : Pat col x (fun j => j ≠ l) M') : False := by
  obtain rfl := pat_one ho hn hc hl hi h (h'.mono fun j hj => hj.1)
  have := h'.1 i hi
  exact ne (nat_near (by linarith) (by linarith))

/-- `z` is not higher than `a`, and lower only if no follower of `F` is more than `3/4` below `a`. -/
def Dn (F : Fin n → Prop) (x : Fin n → ℝ × ℝ) (a z : ℝ × ℝ) : Prop :=
  z.2 ≤ a.2 ∧ (z.2 < a.2 → ∀ j, F j → a.2 - 3 / 4 ≤ (x j).2)

theorem Pat.congr {F : Fin n → Prop} (h : Pat col x F M) (hx : ∀ j, F j → x' j = x j) : Pat col x' F M :=
  ⟨fun j hj => by rw [hx j hj]; exact h.1 j hj, fun j g hj hg => by rw [hx j hj, hx g hg]; exact h.2 j g hj hg⟩

/-! ## The states before the first call -/

/-- **No follower has moved**, and the leader is on the middle column. -/
structure Fz (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L : ℝ) : Prop where
  idle : ∀ j, j ≠ l → y j = x j
  lo : ∀ j, j ≠ l → L ≤ (x j).2
  mid : (x l).1 = 0
  ld : ((y l).1 = 0 ∧ Dn (fun j => j ≠ l) x (x l) (y l)) ∨ (y l).2 = (x l).2 ∨
    ((y l).1 = 0 ∧ ((∃ M, Pat col x (fun j => j ≠ l) M) ∨ ∃ Ξ, ∀ j, j ≠ l → Gd col x Ξ j))

/-- **The follower `i` gave a last signal for a rank `k` that is not its own**, under the level `M`; no other follower has
moved. -/
structure Wr (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L : ℝ) (i : Fin n) (k : ℕ) (M : ℝ) : Prop where
  il : i ≠ l
  ne : k ≠ rr col i
  idle : ∀ j, j ≠ l → j ≠ i → y j = x j
  pat : Pat col x (fun j => j ≠ l ∧ j ≠ i) M
  lo : ∀ j, j ≠ l → j ≠ i → L ≤ (x j).2
  lk : L ≤ M - k
  xi : M - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ M - k
  yi : M - k - 1 / 4 ≤ (y i).2 ∧ (y i).2 ≤ M - k
  y1 : (y i).1 = (x i).1
  pair : ((x i).2 ≠ M - k ∨ (y i).2 ≠ M - k) → ∀ j, j ≠ l → j ≠ i → (x j).2 ≠ M - rr col j → |(x j).1| = |(x i).1|
  dn : (y i).2 < (x i).2 → k = rr col l
  hgt : |(x l).1| < 2 / 5 → (y i).2 < (x i).2 → ∀ g, g ≠ l → g ≠ i → (x g).2 = M - k →
    M - k + 1 ≤ (x l).2 ∨ (x l).2 ≤ M - k - 1
  ld : ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2) ∧ (k = rr col l → Dn (fun j => j ≠ l ∧ j ≠ i) x (x l) (y l))) ∨
    Out (x l) (y l) (fun j => j ≠ l ∧ j ≠ i) x

/-- **All last signals so far are for the right ranks**, under the level `M`: every follower is near its row.  The leader is on the
middle column, or goes outwards or down, or it is on a ray of the service under `M + 1/2` and goes back to `(0, M + 1/2)`. -/
structure Rt (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L M : ℝ) : Prop where
  fl : Fl col x y (fun j => j ≠ l) L M
  dn : ∀ j, j ≠ l → (y j).2 < (x j).2 → rr col j = rr col l ∧ ∀ f, f ≠ l → rr col f = rr col j → |(x j).1| ≤ |(x f).1|
  ld : ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2)) ∨ Out (x l) (y l) (fun j => j ≠ l) (fun j => (0, M - rr col j)) ∨
    ∃ q t t', q ≠ l ∧ 0 ≤ t' ∧ t' ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 (M + 1 / 2) (signalFor col x 0 (M + 1 / 2) q) t ∧
      y l = onWay 0 (M + 1 / 2) (signalFor col x 0 (M + 1 / 2) q) t'

/-- **The invariant**, as long as the state is neither clean nor a complete break. -/
def Jv (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L : ℝ) : Prop :=
  Fz col x y l L ∨ (∃ i k M, Wr col x y l L i k M) ∨ (∃ M, Rt col x y l L M) ∨ (∃ i k M, Cl col x y l L i k M) ∨ Tail col x y l L

/-- The leader moves from the middle column: it stays there, or it goes straight sideways. -/
theorem col_move {F : Fin n → Prop} (hm : Mv x y x') (h0 : (x l).1 = 0) (h : (y l).1 = 0 ∨ (y l).2 = (x l).2) :
    ((x' l).1 = 0 ∧ ((y l).1 = 0 ∨ ((y l).2 = (x l).2 ∧ (x' l).2 = (x l).2))) ∨ Out (x' l) (y l) F s := by
  obtain ⟨β, b0, b1, hx⟩ := hm l
  by_cases h1 : (x' l).1 = 0
  · refine .inl ⟨h1, h.imp_right fun h => ⟨h, ?_⟩⟩
    rw [hx]; unfold partWay; simp only; rw [h]; ring
  · right
    have h2 : (y l).2 = (x l).2 := h.resolve_left fun h => h1 (by rw [hx]; unfold partWay; simp only; rw [h0, h]; ring)
    rw [hx] at h1 ⊢
    exact out_of_col b0 b1 h0 h2 h1

theorem Dn.move {F : Fin n → Prop} (hm : Mv x y x') (h : Dn F x (x l) (y l)) (hF : ∀ j, F j → x' j = x j) :
    Dn F x' (x' l) (y l) := by
  have h1 : (x' l).2 ≤ (x l).2 := hm.le le_rfl h.1
  refine ⟨hm.ge h.1 le_rfl, fun hlt j hj => ?_⟩
  rw [hF j hj]
  linarith [h.2 (hlt.trans_le h1) j hj]

/-! ## The steps -/

theorem Fz.step (h : Fz col x y l L) (C : Ctx col x y e l) (hE : Event col x y x' y') : Jv col x' y' l L := by
  rcases ev_cases hE with ⟨rfl, hm⟩ | ⟨g, hg, rfl, hy, hK⟩
  · have fx : ∀ j, j ≠ l → x' j = x j := fun j hj => hm.fix (h.idle j hj)
    have hs : (y' l).1 = 0 ∨ (y' l).2 = (x l).2 := by
      rcases h.ld with h | h | h
      · exact .inl h.1
      · exact .inr h
      · exact .inl h.1
    rcases col_move (F := fun j => j ≠ l) (s := x') hm h.mid hs with ⟨h1, h2⟩ | hO
    · refine .inl ⟨fun j hj => by rw [fx j hj]; exact h.idle j hj, fun j hj => by rw [fx j hj]; exact h.lo j hj, h1, ?_⟩
      rcases h2 with h2 | ⟨h2, h3⟩
      · rcases h.ld with ⟨-, h⟩ | h | ⟨-, ⟨M, h⟩ | ⟨Ξ, h⟩⟩
        · exact .inl ⟨h2, h.move hm fx⟩
        · exact .inr (.inl (by rw [h]; exact le_antisymm (hm.ge le_rfl h.ge) (hm.le le_rfl h.le)))
        · exact .inr (.inr ⟨h2, .inl ⟨M, h.congr fx⟩⟩)
        · exact .inr (.inr ⟨h2, .inr ⟨Ξ, fun j hj => by unfold Gd; rw [fx j hj]; exact h j hj⟩⟩)
      · exact .inr (.inl (h2.trans h3.symm))
    · refine .inr (.inr (.inr (.inr ⟨x', fun _ _ => rfl, fun j hj => ?_, .inr (.inl ⟨fun j hj => ⟨rfl, ?_⟩, hO⟩)⟩)))
      · rw [fx j hj]; linarith [h.lo j hj]
      · rw [fx j hj]; exact h.idle j hj
  by_cases hgl : g = l
  · subst hgl
    have hyx : y = x' := Ctx.idle h.idle hg
    refine .inl ⟨fun j hj => by rw [hy j hj]; exact h.idle j hj, h.lo, h.mid, ?_⟩
    rcases col_look C.ho C.hn C.hc C.hl h.mid hK with ⟨a, b⟩ | a | ⟨a, b⟩ | ⟨Ξ, a, -, b⟩
    · exact .inl ⟨a, b⟩
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨a, .inl b⟩)
    · rcases b with b | b
      · exact .inr (.inr ⟨b, .inr ⟨Ξ, a⟩⟩)
      · exact absurd a (C.nm hyx h.mid Ξ b)
  · have hyl : y' l = y l := hy l (Ne.symm hgl)
    rcases last_look C.ho C.hn C.hc C.hl h.mid hgl C.nw hK with hz | ⟨M, k, S⟩
    · refine .inl ⟨fun j hj => ?_, h.lo, h.mid, by rw [hyl]; exact h.ld⟩
      by_cases hjg : j = g
      · rw [hjg]; exact hz
      · rw [hy j hjg]; exact h.idle j hj
    have oth : ∀ j, j ≠ l → j ≠ g → y' j = x' j := fun j hj hjg => by rw [hy j hjg]; exact h.idle j hj
    have hpr : ((x' g).2 ≠ M - k ∨ (y' g).2 ≠ M - k) → ∀ j, j ≠ l → j ≠ g → (x' j).2 ≠ M - rr col j →
        |(x' j).1| = |(x' g).1| := fun h' => by
      by_cases hx : (x' g).2 = M - k
      · have h' := h'.resolve_left (not_not.2 hx)
        exact (S.down (by rw [hx]; exact lt_of_le_of_ne S.new.2 h')).2.2.1
      · exact S.pair hx
    have hs : (y l).1 = 0 ∨ (y l).2 = (x' l).2 := by
      rcases h.ld with h | h | h
      · exact .inl h.1
      · exact .inr h
      · exact .inl h.1
    by_cases hk : k = rr col g
    · -- the right rank
      subst hk
      refine .inr (.inr (.inl ⟨M, ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j f hj hf a b => ?_⟩,
        fun j hj hlt => ?_, .inl ⟨h.mid, by rw [hyl]; exact hs⟩⟩))
      · by_cases hjg : j = g
        · rw [hjg]; exact S.own
        · exact S.pat.1 j ⟨hj, hjg⟩
      · by_cases hjg : j = g
        · rw [hjg]; exact S.new
        · rw [oth j hj hjg]; exact S.pat.1 j ⟨hj, hjg⟩
      · by_cases hjg : j = g
        · rw [hjg]; linarith [h.lo g hgl, S.own.2]
        · linarith [h.lo j hj, (S.pat.1 j ⟨hj, hjg⟩).2]
      · by_cases hjg : j = g
        · rw [hjg]; exact S.side
        · rw [oth j hj hjg]
      · by_cases hjg : j = g <;> by_cases hfg : f = g
        · rw [hjg, hfg]
        · rw [hjg] at a ⊢
          rw [oth f hf hfg, or_self] at b
          exact (hpr a f hf hfg b).symm
        · rw [hfg] at b ⊢
          rw [oth j hj hjg, or_self] at a
          exact hpr b j hj hjg a
        · rw [oth j hj hjg, or_self] at a
          rw [oth f hf hfg, or_self] at b
          exact S.pat.2 j f ⟨hj, hjg⟩ ⟨hf, hfg⟩ a b
      · by_cases hjg : j = g
        · rw [hjg] at hlt ⊢
          refine ⟨(S.down hlt).1, fun f hf hfr => ?_⟩
          by_cases hfg : f = g
          · rw [hfg]
          · exact (S.down hlt).2.1 f hf hfg hfr
        · rw [oth j hj hjg] at hlt; exact absurd hlt (lt_irrefl _)
    · -- a wrong rank
      refine .inr (.inl ⟨g, k, M, hgl, hk, oth, S.pat, fun j hj _ => h.lo j hj, by linarith [h.lo g hgl, S.own.2], S.own, S.new,
        S.side, hpr, fun hlt => (S.down hlt).1, fun _ hlt f _ _ _ => ?_, .inl ⟨h.mid, by rw [hyl]; exact hs, fun hkl => ?_⟩⟩)
      · have k1 : (1 : ℝ) ≤ k := by exact_mod_cast S.k1
        rcases (S.down hlt).2.2.2 with h' | ⟨k₀, -, h1, h2⟩
        · left; linarith
        · rw [h2]
          rcases lt_or_gt_of_ne h1 with h1 | h1
          · have : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast h1
            left; linarith
          · have : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast h1
            right; linarith
      · rw [hyl]
        rcases h.ld with ⟨-, h1, h2⟩ | h' | ⟨-, ⟨M', h'⟩ | ⟨Ξ, h'⟩⟩
        · exact ⟨h1, fun hlt j hj => h2 hlt j hj.1⟩
        · exact ⟨h'.le, fun hlt => absurd h' hlt.ne⟩
        · exact (wrong_pat C.ho C.hn C.hc C.hl hgl S.pat S.own.1 S.own.2 hk h').elim
        · exact (no_twin C.tw (wrong_good C.ho C.hn C.hc C.hl hgl S.pat S.own.1 S.own.2 hk h').2 hkl hk).elim

namespace Wr

/-- If all followers are good for one height, the state is idle. -/
theorem still (h : Wr col x y l L i k M) (C : Ctx col x y e l) (hg : ∀ j, j ≠ l → Gd col x Ξ j) : ∀ j, j ≠ l → y j = x j := by
  obtain ⟨a1, a2⟩ := wrong_good C.ho C.hn C.hc C.hl h.il h.pat h.xi.1 h.xi.2 h.ne hg
  intro j hj
  by_cases hji : j = i
  · subst hji
    refine Prod.ext h.y1 (le_antisymm (by rw [a1]; exact h.yi.2) (not_lt.1 fun hlt => ?_))
    exact no_twin C.tw a2 (h.dn hlt) h.ne
  · exact h.idle j hj hji

/-- **A call of another follower**: all but it are at rest on the height `Ξ`. -/
theorem other (h : Wr col x y l L i k M) (C : Ctx col x y e l) (_hj : j ≠ l) (hji : j ≠ i)
    (hG : ∀ g, g ≠ l → g ≠ j → Gd col x Ξ g) (p1 : Ξ - 1 / 3 < (x l).2) (p2 : (x l).2 < Ξ) (p3 : |(x l).1| < 2 / 5) :
    (y i = x i) ∧ ∀ g, g ≠ l → g ≠ j → (x g).2 = Ξ := by
  have key : ∀ g, g ≠ l → g ≠ i → g ≠ j → (x i).2 = Ξ ∧ (x g).2 = Ξ ∧ rr col g = k := fun g hg hgi hgj => by
    obtain ⟨r1, r2⟩ := h.pat.1 g ⟨hg, hgi⟩
    obtain ⟨q1, q2⟩ := h.xi
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rcases hG i h.il (Ne.symm hji) with a | a <;> rcases hG g hg hgj with b | b
    · exact ⟨a, b, nat_near (by linarith) (by linarith)⟩
    · rw [row_eq] at b; linarith
    · rw [row_eq] at a
      exact (nat_gap (p := k) (q := rr col i + rr col g) (by push_cast; linarith) (by push_cast; linarith)).elim
    · rw [row_eq] at a b
      exact absurd (nat_near (by linarith) (by linarith)) h.ne
  obtain ⟨g, f, g1, g2, g3, f1, f2, f3, hgf⟩ := two_more C.hn l i j
  obtain ⟨e1, e2, e3⟩ := key g g1 g2 g3
  obtain ⟨-, e2', e3'⟩ := key f f1 f2 f3
  have ex : (x i).2 = M - k := by
    by_contra hne
    have a := h.pair (.inl hne) g g1 g2 (by rw [e2, e3, ← e1]; exact hne)
    have b := h.pair (.inl hne) f f1 f2 (by rw [e2', e3', ← e1]; exact hne)
    have a := (abs_cases C.ho C.hn C.hc C.hl g1 h.il a).resolve_left g2
    have b := (abs_cases C.ho C.hn C.hc C.hl f1 h.il b).resolve_left f2
    exact hgf (same_col C.hc (C.inn g1) (C.inn f1) (a.trans b.symm))
  refine ⟨Prod.ext h.y1 (le_antisymm (by rw [ex]; exact h.yi.2) (not_lt.1 fun hlt => ?_)), fun f hf hfj => ?_⟩
  · rcases h.hgt p3 hlt g g1 g2 (by rw [e2, ← e1, ex]) with h' | h' <;> linarith
  · by_cases hfi : f = i
    · rw [hfi]; exact e1
    · exact (key f hf hfi hfj).2.1

theorem low (h : Wr col x y l L i k M) (hj : j ≠ l) : L - 1 / 4 ≤ (x j).2 := by
  by_cases hji : j = i
  · rw [hji]; linarith [h.xi.1, h.lk]
  · linarith [h.lo j hj hji]

/-- The leader's heights near the middle column. -/
theorem down (h : Wr col x y l L i k M) (h1 : |(x l).1| < 2 / 5) (hk : k = rr col l) :
    Dn (fun j => j ≠ l ∧ j ≠ i) x (x l) (y l) := by
  rcases h.ld with ⟨-, -, h⟩ | h
  · exact h hk
  · exact (h.near h1).2

theorem move (h : Wr col x y l L i k M) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1) (hm : Mv x y x') : Wr col x' y l L i k M := by
  have fx : ∀ j, j ≠ l → j ≠ i → x' j = x j := fun j hj hji => hm.fix (h.idle j hj hji)
  have hld : ((x' l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x' l).2) ∧
      (k = rr col l → Dn (fun j => j ≠ l ∧ j ≠ i) x' (x' l) (y l))) ∨ Out (x' l) (y l) (fun j => j ≠ l ∧ j ≠ i) x' := by
    rcases h.ld with ⟨h1, h2, h3⟩ | h'
    · rcases col_move (F := fun j => j ≠ l ∧ j ≠ i) (s := x') hm h1 h2 with ⟨a, b⟩ | hO
      · exact .inl ⟨a, b.imp_right fun b => b.1.trans b.2.symm, fun hk => (h3 hk).move hm fun j hj => fx j hj.1 hj.2⟩
      · exact .inr hO
    · obtain ⟨β, b0, b1, hx⟩ := hm l
      right
      rw [hx]
      exact (h'.move b0 b1).mono fun j hj => ⟨hj, fx j hj.1 hj.2⟩
  have back : |(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 := fun hlt => by
    rcases h.ld with ⟨h1, -⟩ | h'
    · rw [h1, abs_zero]; norm_num
    · obtain ⟨β, b0, b1, hx⟩ := hm l
      rw [hx] at hlt
      exact ((h'.way b0 b1).1 hlt).1
  refine ⟨h.il, h.ne, fun j hj hji => by rw [fx j hj hji]; exact h.idle j hj hji, h.pat.congr fun j hj => fx j hj.1 hj.2,
    fun j hj hji => by rw [fx j hj hji]; exact h.lo j hj hji, h.lk, ⟨hm.ge h.xi.1 h.yi.1, hm.le h.xi.2 h.yi.2⟩, h.yi,
    by rw [hab i h.il]; exact h.y1, fun ho j hj hji hne => ?_, fun hlt => h.dn (hm.lt hlt), fun hlt hd g hg hgi hgk => ?_, hld⟩
  · rw [fx j hj hji] at hne ⊢
    rw [hab i h.il]
    refine h.pair ?_ j hj hji hne
    by_contra hno
    push Not at hno
    exact ho.elim (fun h' => h' (le_antisymm (hm.le hno.1.le hno.2.le) (hm.ge hno.1.ge hno.2.ge))) fun h' => h' hno.2
  · rw [fx g hg hgi] at hgk
    have hd' := hm.lt hd
    obtain ⟨d1, d2⟩ := h.down (back hlt) (h.dn hd')
    rcases h.hgt (back hlt) hd' g hg hgi hgk with h' | h'
    · left
      have : ¬ (y l).2 < (x l).2 := fun h3 => by linarith [d2 h3 g ⟨hg, hgi⟩]
      exact hm.ge h' (by linarith)
    · right; exact hm.le h' (d1.trans h')

theorem step (h : Wr col x y l L i k M) (C : Ctx col x y e l) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1)
    (hE : Event col x y x' y') : Jv col x' y' l L := by
  rcases ev_cases hE with ⟨rfl, hm⟩ | ⟨g, hg, rfl, hy, hK⟩
  · exact .inr (.inl ⟨i, k, M, h.move hab hm⟩)
  have lead : ∀ {z}, g = l → y' l = z → (((x' l).1 = 0 ∧ (z.1 = 0 ∨ z.2 = (x' l).2) ∧
      (k = rr col l → Dn (fun j => j ≠ l ∧ j ≠ i) x' (x' l) z)) ∨ Out (x' l) z (fun j => j ≠ l ∧ j ≠ i) x') →
      Jv col x' y' l L := fun {z} hgl hz hld => by
    subst hgl
    refine .inr (.inl ⟨i, k, M, h.il, h.ne, fun j hj hji => by rw [hy j hj]; exact h.idle j hj hji, h.pat, h.lo, h.lk, h.xi, ?_, ?_,
      ?_, ?_, ?_, by rw [hz]; exact hld⟩) <;> rw [hy i h.il]
    · exact h.yi
    · exact h.y1
    · exact h.pair
    · exact h.dn
    · exact h.hgt
  by_cases h0 : (x' l).1 = 0
  · -- the leader is on the middle column
    have hld := h.ld.resolve_right fun h' => absurd h0 (left_ne_zero_of_mul h'.side.ne')
    by_cases hgl : g = l
    · refine lead hgl rfl (.inl ⟨h0, ?_⟩)
      subst hgl
      rcases col_look C.ho C.hn C.hc C.hl h0 hK with ⟨a, b⟩ | a | ⟨-, M', b⟩ | ⟨Ξ, a, -, b⟩
      · exact ⟨.inl a, fun _ => ⟨b.1, fun hlt j hj => b.2 hlt j hj.1⟩⟩
      · exact ⟨.inr a, fun _ => ⟨a.le, fun hlt => absurd a hlt.ne⟩⟩
      · exact (wrong_pat C.ho C.hn C.hc C.hl h.il h.pat h.xi.1 h.xi.2 h.ne b).elim
      · rcases b with b | b
        · exact ⟨.inl b, fun hk => (no_twin C.tw (wrong_good C.ho C.hn C.hc C.hl h.il h.pat h.xi.1 h.xi.2 h.ne a).2 hk h.ne).elim⟩
        · exact absurd a (C.nm (Ctx.idle (h.still C a) hg) h0 Ξ b)
    have hyl : y' l = y l := hy l (Ne.symm hgl)
    have hlook := last_look C.ho C.hn C.hc C.hl h0 hgl C.nw hK
    by_cases hgi : g = i
    · subst hgi
      right; left
      rcases hlook with hz | ⟨M', k', S⟩
      · refine ⟨g, k, M, h.il, h.ne, fun j hj hji => by rw [hy j hji]; exact h.idle j hj hji, h.pat, h.lo, h.lk, h.xi, by
          rw [hz]; exact h.xi, by rw [hz], fun ho => h.pair (.inl ?_), fun hlt => ?_, fun _ hlt => ?_, by rw [hyl]; exact h.ld⟩
        · rw [hz, or_self] at ho; exact ho
        · rw [hz] at hlt; exact absurd hlt (lt_irrefl _)
        · rw [hz] at hlt; exact absurd hlt (lt_irrefl _)
      · obtain rfl := pat_one C.ho C.hn C.hc C.hl hgl h.pat S.pat
        obtain rfl : k = k' := nat_near (by linarith [h.xi.2, S.own.1]) (by linarith [h.xi.1, S.own.2])
        refine ⟨g, k, M, h.il, h.ne, fun j hj hji => by rw [hy j hji]; exact h.idle j hj hji, h.pat, h.lo, h.lk, h.xi, S.new,
          S.side, fun ho => ?_, fun hlt => (S.down hlt).1, fun _ hlt f _ _ _ => ?_, by rw [hyl]; exact h.ld⟩
        · by_cases hx : (x' g).2 = M - k
          · have h' := ho.resolve_left (not_not.2 hx)
            exact (S.down (by rw [hx]; exact lt_of_le_of_ne S.new.2 h')).2.2.1
          · exact S.pair hx
        · have k1 : (1 : ℝ) ≤ k := by exact_mod_cast S.k1
          rcases (S.down hlt).2.2.2 with h' | ⟨k₀, -, h1, h2⟩
          · left; linarith
          · rw [h2]
            rcases lt_or_gt_of_ne h1 with h1 | h1
            · have : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast h1
              left; linarith
            · have : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast h1
              right; linarith
    · rcases hlook with hz | ⟨M', k', S⟩
      · have : y' = y := funext fun j => by
          by_cases hj : j = g
          · rw [hj, hz, hg]
          · exact hy j hj
        rw [this]; exact .inr (.inl ⟨i, k, M, h⟩)
      · exfalso
        obtain ⟨f, f1, f2, f3⟩ := fourth C.hn l i g
        have a := h.pat.1 f ⟨f1, f2⟩
        have b := S.pat.1 f ⟨f1, f3⟩
        have c := S.pat.1 i ⟨h.il, Ne.symm hgi⟩
        exact h.ne (nat_near (by linarith [h.xi.2, a.1, b.2, c.1, a.2, b.1]) (by linarith [h.xi.1, a.1, b.2, c.2, a.2, b.1]))
  -- the leader is beside the middle column
  have hO := h.ld.resolve_left fun h' => h0 h'.1
  by_cases hgl : g = l
  · subst hgl
    rcases off_look C.ho C.hn C.hc C.hl h0 hK with ⟨V, v1, v2, v3⟩ | hw | ⟨hN, Ξ, hS, hz | ⟨hG, -⟩⟩ | hO'
    · have hyx := Ctx.idle (h.still C (Ξ := V) fun j hj => .inl (v1 j hj)) hg
      obtain ⟨f, f1, -⟩ := fourth C.hn g g g
      exact .inr (.inr (.inr (.inr (.of_calm (fun j hj => h.low hj) (by rw [← v1 f f1]; exact h.low f1)
        (C.home hyx h0 v1 v2 v3 hy hK)))))
    · exact absurd hw C.nw
    · exact lead rfl hz (.inr (Out.self h0))
    · exact absurd hS (C.ns (Ctx.idle (h.still C hG) hg) h0 hN Ξ)
    · exact lead rfl rfl (.inr (hO'.mono fun j hj => ⟨hj.1, rfl⟩))
  have hyl : y' l = y l := hy l (Ne.symm hgl)
  rcases call_look C.ho C.hn C.hc C.hl h0 hgl C.nw hK with hz | ⟨Ξ, k', k1, k2, hX, hG, r1, r2, -, -, -⟩
  · have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hg]
      · exact hy j hj
    rw [this]; exact .inr (.inl ⟨i, k, M, h⟩)
  refine .inr (.inr (.inr (.inr (.of_call (fun j hj => h.low hj) (C.called (i := g) (Ξ := Ξ) (k := k') ?_ h0 hgl ?_ k1 k2 hX hG r1 r2
    hy)))))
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

end Wr

end states

/-! ## The step while all last signals are for the right ranks -/

section states

variable {n m : ℕ} {x y x' y' s : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {z : ℝ × ℝ}
  {M M' Ξ L : ℝ} {k : ℕ}

/-- A point of a ray at a full distance is its end. -/
theorem way_one {S X : ℝ × ℝ} {t : ℝ} (hS : S.1 ^ 2 + (S.2 - Ξ) ^ 2 = 1 / 9) (hX : X.1 ^ 2 + (X.2 - Ξ) ^ 2 = 1 / 9)
    (t0 : 0 ≤ t) (ht : X = onWay 0 Ξ S t) : X = S := by
  have e1 : X.1 = t * S.1 := by rw [ht]; unfold onWay; simp only; ring
  have e2 : X.2 - Ξ = t * (S.2 - Ξ) := by rw [ht]; unfold onWay; simp only; ring
  rw [e1, e2] at hX
  have h1 : t ^ 2 = 1 := by linear_combination 9 * hX - 9 * t ^ 2 * hS
  have h2 : t = 1 := by nlinarith
  rw [ht, h2, onWay_one]

namespace Rt

variable (h : Rt col x y l L M)
include h

theorem gd (C : Ctx col x y e l) (hg : ∀ j, j ≠ l → Gd col x Ξ j) : Ξ = M + 1 / 2 ∧ ∀ j, j ≠ l → (x j).2 = rowOf col Ξ j :=
  pat_good C.ho C.hn C.h2 C.tw C.hc C.hl h.fl.pat hg

theorem move (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1) (hm : Mv x y x') : Rt col x' y l L M := by
  refine ⟨h.fl.mv hm hab, fun j hj hlt => ?_, ?_⟩
  · obtain ⟨a, b⟩ := h.dn j hj (hm.lt hlt)
    exact ⟨a, fun f hf hr => by rw [hab j hj, hab f hf]; exact b f hf hr⟩
  rcases h.ld with ⟨h1, h2⟩ | hO | ⟨q, t, t', hq, t0, tt, t1, e1, e2⟩
  · rcases col_move (F := fun j => j ≠ l) (s := fun j => (0, M - rr col j)) hm h1 h2 with ⟨a, b⟩ | hO
    · exact .inl ⟨a, b.imp_right fun b => b.1.trans b.2.symm⟩
    · exact .inr (.inl hO)
  · obtain ⟨β, b0, b1, hx⟩ := hm l
    rw [hx]; exact .inr (.inl (hO.move b0 b1))
  · obtain ⟨β, b0, b1, hx⟩ := hm l
    have es : signalFor col x' 0 (M + 1 / 2) q = signalFor col x 0 (M + 1 / 2) q := by unfold signalFor; rw [hab q hq]
    refine .inr (.inr ⟨q, t + β * (t' - t), t', hq, t0, ?_, ?_, ?_, by rw [es]; exact e2⟩)
    · nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 tt)]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 tt)]
    · rw [es, hx, e1, e2]; unfold partWay onWay; ext <;> simp only <;> ring

/-- The leader looks. -/
theorem lead (hy : ∀ j, j ≠ l → y' j = y j)
    (hld : ((x l).1 = 0 ∧ ((y' l).1 = 0 ∨ (y' l).2 = (x l).2)) ∨ Out (x l) (y' l) (fun j => j ≠ l) (fun j => (0, M - rr col j)) ∨
      ∃ q t t', q ≠ l ∧ 0 ≤ t' ∧ t' ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 (M + 1 / 2) (signalFor col x 0 (M + 1 / 2) q) t ∧
        y' l = onWay 0 (M + 1 / 2) (signalFor col x 0 (M + 1 / 2) q) t') : Rt col x y' l L M :=
  ⟨h.fl.look hy, fun j hj => by rw [hy j hj]; exact h.dn j hj, hld⟩

theorem low (hj : j ≠ l) : L - 1 / 4 ≤ (x j).2 := h.fl.low hj

/-- Everything but the leader's target after a last signal. -/
theorem last (C : Ctx col x y e l) (hgl : g ≠ l) (hy : ∀ j, j ≠ g → y' j = y j) (S : LastSig col x l g (y' g) M' k) :
    Rt col x y' l L M := by
  obtain rfl := pat_one C.ho C.hn C.hc C.hl hgl (h.fl.pat.mono fun j hj => hj.1) S.pat
  obtain ⟨u1, u2⟩ := h.fl.xr g hgl
  obtain ⟨v1, v2⟩ := S.own
  obtain rfl : k = rr col g := nat_near (by linarith) (by linarith)
  have hpr : ((x g).2 ≠ M - rr col g ∨ (y' g).2 ≠ M - rr col g) → ∀ j, j ≠ l → j ≠ g →
      ((x j).2 ≠ M - rr col j ∨ (y j).2 ≠ M - rr col j) → |(x j).1| = |(x g).1| := fun h' j hj hjg a => by
    by_cases hx : (x g).2 = M - rr col g
    · have h' := h'.resolve_left (not_not.2 hx)
      obtain ⟨d1, d2, d3, -⟩ := S.down (by rw [hx]; exact lt_of_le_of_ne S.new.2 h')
      by_cases hxj : (x j).2 = M - rr col j
      · have a := a.resolve_left (not_not.2 hxj)
        obtain ⟨f1, f2⟩ := h.dn j hj (by rw [hxj]; exact lt_of_le_of_ne (h.fl.yr j hj).2 a)
        exact le_antisymm (f2 g hgl (d1.trans f1.symm)) (d2 j hj hjg (f1.trans d1.symm))
      · exact d3 j hj hjg hxj
    · exact h.fl.pair j g hj hgl a (.inl hx)
  refine ⟨⟨h.fl.xr, fun j hj => ?_, h.fl.lo, fun j hj => ?_, fun j f hj hf a b => ?_⟩, fun j hj hlt => ?_, by
    rw [hy l (Ne.symm hgl)]; exact h.ld⟩
  · by_cases hjg : j = g
    · rw [hjg]; exact S.new
    · rw [hy j hjg]; exact h.fl.yr j hj
  · by_cases hjg : j = g
    · rw [hjg]; exact S.side
    · rw [hy j hjg]; exact h.fl.y1 j hj
  · by_cases hjg : j = g <;> by_cases hfg : f = g
    · rw [hjg, hfg]
    · rw [hjg] at a ⊢
      rw [hy f hfg] at b
      exact (hpr a f hf hfg b).symm
    · rw [hfg] at b ⊢
      rw [hy j hjg] at a
      exact hpr b j hj hjg a
    · rw [hy j hjg] at a
      rw [hy f hfg] at b
      exact h.fl.pair j f hj hf a b
  · by_cases hjg : j = g
    · rw [hjg] at hlt ⊢
      refine ⟨(S.down hlt).1, fun f hf hfr => ?_⟩
      by_cases hfg : f = g
      · rw [hfg]
      · exact (S.down hlt).2.1 f hf hfg hfr
    · rw [hy j hjg] at hlt; exact h.dn j hj hlt

theorem step (C : Ctx col x y e l) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1) (hE : Event col x y x' y') : Jv col x' y' l L := by
  have keep : Rt col x' y' l L M → Jv col x' y' l L := fun h => .inr (.inr (.inl ⟨M, h⟩))
  rcases ev_cases hE with ⟨rfl, hm⟩ | ⟨g, hg, rfl, hy, hK⟩
  · exact keep (h.move hab hm)
  have stay : y' g = x' g → Jv col x' y' l L := fun hz => by
    have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hg]
      · exact hy j hj
    rw [this] at keep ⊢; exact keep h
  by_cases h0 : (x' l).1 = 0
  · by_cases hgl : g = l
    · subst hgl
      refine keep (h.lead hy (.inl ⟨h0, ?_⟩))
      rcases col_look C.ho C.hn C.hc C.hl h0 hK with ⟨a, -⟩ | a | ⟨a, -⟩ | ⟨Ξ, a, ⟨j, hj, hj'⟩, -⟩
      · exact .inl a
      · exact .inr a
      · exact .inl a
      · exact absurd ((h.gd C a).2 j hj) hj'
    · rcases last_look C.ho C.hn C.hc C.hl h0 hgl C.nw hK with hz | ⟨M', k, S⟩
      · exact stay hz
      · exact keep (h.last C hgl hy S)
  -- the leader is beside the middle column
  by_cases hgl : g = l
  · subst hgl
    rcases off_look C.ho C.hn C.hc C.hl h0 hK with ⟨V, v1, -, -⟩ | hw | ⟨hN, Ξ, hS, hz | ⟨hG, ⟨M', hP, β, b0, b1, hz⟩ | ⟨Ξ', a, j, hj, hj'⟩⟩⟩ | hO
    · exfalso
      obtain ⟨p, q, hp, hq, hpq⟩ := two_ranks C.h2 C.tw g
      obtain ⟨p1, p2⟩ := h.fl.xr p hp
      obtain ⟨q1, q2⟩ := h.fl.xr q hq
      rw [v1 p hp] at p1 p2
      rw [v1 q hq] at q1 q2
      exact hpq (nat_near (by linarith) (by linarith))
    · exact absurd hw C.nw
    · exact keep (h.lead hy (.inr (.inl (by rw [hz]; exact Out.self h0))))
    · obtain ⟨rfl, -⟩ := h.gd C hG
      obtain ⟨i, hi, -⟩ := fourth C.hn g g g
      obtain rfl := pat_one C.ho C.hn C.hc C.hl hi (h.fl.pat.mono fun j hj => hj.1) (hP.mono fun j hj => hj.1)
      obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -⟩ := hS
      refine keep (h.lead hy (.inr (.inr ⟨q, t, t * (1 - β), hq, mul_nonneg t0 (sub_nonneg.2 b1), ?_, t1, ht, ?_⟩)))
      · nlinarith [mul_nonneg t0 b0]
      · rw [hz]
        have e1 := congrArg Prod.fst ht
        have e2 := congrArg Prod.snd ht
        unfold onWay at e1 e2 ⊢
        unfold partWay
        simp only at e1 e2
        ext <;> simp only
        · rw [e1]; ring
        · rw [e2]; ring
    · exact absurd ((h.gd C a).2 j hj) hj'
    · exact keep (h.lead hy (.inr (.inl ⟨hO.side, fun h' => ⟨(hO.near h').1, (hO.near h').2.1, fun hz j hj =>
        ((hO.near h').2.2 hz j hj).trans (h.fl.xr j hj).2⟩, hO.far⟩)))
  have hyl : y' l = y l := hy l (Ne.symm hgl)
  rcases call_look C.ho C.hn C.hc C.hl h0 hgl C.nw hK with hz | ⟨Ξ, k, k1, k2, hX, hG, r1, r2, z1, z2, z3⟩
  · exact stay hz
  obtain ⟨p1, p2, p3, p4, p5⟩ := sig_facts C.ho (C.onc hgl) (C.fol hgl) k1 k2 Ξ
  rw [← hX] at p1 p2 p3 p4 p5
  obtain ⟨u1, u2⟩ := h.fl.xr g hgl
  have hpat : Pat col x' (fun j => j ≠ l ∧ j ≠ g) M := h.fl.pat.mono fun j hj => hj.1
  obtain ⟨f, f1, f2, f3⟩ := hpat.exact C.ho C.hn C.hc C.hl hgl
  have rf := rr_one col f
  -- a call for the right rank changes nothing
  have right : Ξ = M + 1 / 2 → k = rr col g → Jv col x' y' l L := fun hΞ hk => by
    subst hΞ; subst hk
    refine stay (Prod.ext z1 (le_antisymm z3 (le_trans ?_ z2)))
    unfold row; linarith
  rcases h.ld with ⟨h1, -⟩ | hO | ⟨q, t, t', hq, t0, tt, t1, e1, -⟩
  · exact absurd h1 h0
  swap
  · -- the leader is on a ray
    have sq := sig_facts C.ho (C.onc hq) (C.fol hq) (rk_pos (mem_palette col q)) (rk_le (palette col) (col q)) (M + 1 / 2)
    have ht0 := t0.trans tt
    rcases gd_exact f3 (hG f f1 f2) with rfl | rfl
    · have := way_one sq.1 p1 ht0 e1
      obtain ⟨d1, d2⟩ := sig_dec C.ho (C.onc hgl) (C.fol hgl) (C.onc hq) (C.fol hq) k1 k2 (rk_pos (mem_palette col q))
        (rk_le (palette col) (col q)) (hX.symm.trans this)
      obtain rfl : g = q := same_col C.hc (C.inn hgl) (C.inn hq) d1
      exact right rfl d2
    · exfalso
      have e2 : (x' l).2 = M + 1 / 2 + t * ((signalFor col x' 0 (M + 1 / 2) q).2 - (M + 1 / 2)) := congrArg Prod.snd e1
      have s3 : M + 1 / 2 - 1 / 3 < (signalFor col x' 0 (M + 1 / 2) q).2 := sq.2.2.1
      nlinarith
  rcases gd_exact f3 (hG f f1 f2) with rfl | rfl
  · by_cases hk : k = rr col g
    · exact right rfl hk
    -- the wrong rank
    refine .inr (.inr (.inr (.inl ⟨g, k, M, hgl, k1, k2, hk, (h.fl.mono fun j hj => hj.1).look fun j hj => hy j hj.2, z1, ?_, ?_, ?_,
      fun hlt => ?_⟩)))
    · rw [hyl]; exact ⟨hO.side, fun h' => ⟨(hO.near h').1, (hO.near h').2.1, fun _ _ hf => hf.elim⟩, hO.far⟩
    · rw [← hX]; have := sq_pos_of_ne_zero h0; nlinarith
    · rw [← hX]
    · rw [← hX, hyl]
      refine ⟨rfl, le_antisymm (hO.near hlt).2.1 (not_lt.1 fun hz => ?_)⟩
      have := (hO.near hlt).2.2 hz f f1
      simp only at this
      linarith
  · -- a call under the height of a follower
    have all : ∀ j, j ≠ l → j ≠ g → rr col j = rr col f ∧ (x' j).2 = M - rr col f := fun j hj hjg => by
      obtain ⟨a1, a2⟩ := hpat.1 j ⟨hj, hjg⟩
      obtain ⟨b1, b2⟩ := gd_low a1 a2 (hG j hj hjg)
      exact ⟨b1, by rw [b2, b1]⟩
    have hne : rr col f ≠ rr col g := fun hfg => by
      obtain ⟨p, q, hp, hq, hpq⟩ := two_ranks C.h2 C.tw l
      have key : ∀ p, p ≠ l → rr col p = rr col f := fun p hp => by
        by_cases hpg : p = g
        · rw [hpg, hfg]
        · exact (all p hp hpg).1
      exact hpq ((key p hp).trans (key q hq).symm)
    have idle : ∀ j, j ≠ l → y j = x' j := fun j hj => by
      by_cases hjg : j = g
      · rw [hjg]; exact hg
      · obtain ⟨b1, b2⟩ := all j hj hjg
        refine Prod.ext (h.fl.y1 j hj) (le_antisymm (by rw [b2, ← b1]; exact (h.fl.yr j hj).2) (not_lt.1 fun hlt => ?_))
        exact no_twin C.tw (fun j hj hjg => (all j hj hjg).1) (b1.symm.trans (h.dn j hj hlt).1) hne
    refine .inr (.inr (.inr (.inr (.of_call (fun j hj => h.low hj) (C.called idle h0 hgl ?_ k1 k2 hX hG r1 r2 hy)))))
    exact ⟨hO.side, fun h' => ⟨(hO.near h').1, (hO.near h').2.1, fun _ j hj => by rw [(all j hj.1 hj.2).2]; linarith⟩, hO.far⟩

end Rt

/-- **One event** in a state that is neither clean nor a complete break, before the first call. -/
theorem jv_step (h : Fz col x y l L ∨ (∃ i k M, Wr col x y l L i k M) ∨ (∃ M, Rt col x y l L M) ∨ ∃ i k M, Cl col x y l L i k M)
    (C : Ctx col x y e l) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1) (hE : Event col x y x' y') : Jv col x' y' l L := by
  rcases h with h | ⟨i, k, M, h⟩ | ⟨M, h⟩ | ⟨i, k, M, h⟩
  · exact h.step C hE
  · exact h.step C hab hE
  · exact h.step C hab hE
  · exact .inr (.inr (.inr (.inl ⟨i, k, M, h.step C hab hE⟩)))

/-- Some follower is at most `1/4` below the start. -/
theorem Jv.top (hn : 5 ≤ n) (h : Jv col x y l L) : ∃ f, f ≠ l ∧ L - 1 / 4 ≤ (x f).2 := by
  obtain ⟨f, hf, -⟩ := fourth hn l l l
  rcases h with h | ⟨i, k, M, h⟩ | ⟨M, h⟩ | ⟨i, k, M, h⟩ | ⟨s', -, hL, ⟨V, hV, h⟩ | h | ⟨a, Ξ, k, P, h⟩⟩
  · exact ⟨f, hf, by linarith [h.lo f hf]⟩
  · exact ⟨f, hf, h.low hf⟩
  · exact ⟨f, hf, h.low hf⟩
  · obtain ⟨g, hg, hgi, -⟩ := fourth hn l i i
    exact ⟨g, hg, h.fl.low ⟨hg, hgi⟩⟩
  · exact ⟨f, hf, hV.trans (h.floor f).1⟩
  · exact ⟨f, hf, by rw [(h.1 f hf).1]; exact hL f hf⟩
  · obtain ⟨g, hg, hga, -⟩ := fourth hn l a a
    exact ⟨g, hg, by rw [(h.rest g hg hga).1.1]; exact hL g hg⟩

end states

/-! ## Runs -/

section states

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The invariant along a run** whose leader `l` starts on the middle column. -/
theorem jv_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : Framed α c (r.posAt 0) (aimAt r 0)) (hg0 : aimAt r 0 = r.posAt 0)
    {l : Fin w.1.n} (hl : Leads (plc r α c 0) 0 l) (h0 : (plc r α c 0 l).1 = 0) {L : ℝ} (hL : ∀ j, L ≤ (plc r α c 0 j).2) (T : ℕ)
    (hT : ∀ s < T, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s) :
    Leads (plc r α c T) 0 l ∧ Jv w.1.col (plc r α c T) (tgt r α c T) l L := by
  induction T with
  | zero =>
    have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [hg0]
    exact ⟨hl, .inl ⟨fun j _ => by rw [ta], fun j _ => hL j, h0, .inr (.inl (by rw [ta]))⟩⟩
  | succ T ih =>
    obtain ⟨hl', hI⟩ := ih fun s hs => hT s (by omega)
    have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hF T (Nat.zero_le T)
    obtain ⟨-, e, he⟩ := id hFr
    have hc : ∀ j, FCol w.1.n (e j) (plc r α c T j).1 := fun j => (he j).1
    have hc' := SevenSpan.cells_succ hr hn hFr he
    have hab : ∀ j, j ≠ l → (plc r α c (T + 1) j).1 = (plc r α c T j).1 := fun j hj => by
      have hin := (foll_iff ho hn hc hl').2 hj
      rw [col_at hc hin, col_at hc' (SevenSpan.inner_same hn hc hc' hin)]
    refine ⟨SevenSpan.lead_same hn hc hc' hl', ?_⟩
    obtain ⟨hC, hW⟩ := hT T (by omega)
    have hE := SevenSpan.run_units hr hn h2 hFr
    have ns : tgt r α c T = plc r α c T → (plc r α c T l).1 ≠ 0 → Near (plc r α c T l).1 0 → ∀ Ξ, ¬ Srv w.1.col (plc r α c T) l Ξ :=
      fun hyx h0' hN Ξ hS => hC (SevenSpanOdd.srv_clean ho hn h2 w.2.2.2 hFr hyx hl' h0' hN hS)
    have C : Ctx w.1.col (plc r α c T) (tgt r α c T) e l := ⟨ho, hn, h2, w.2.2.2, hc, hl', hW, ns,
      fun hyx h0' Ξ hv hG => hC (clean_mid ho hn h2 w.2.2.2 hFr hyx hl' h0' hv hG)⟩
    have tail : Tail w.1.col (plc r α c T) (tgt r α c T) l L → Jv w.1.col (plc r α c (T + 1)) (tgt r α c (T + 1)) l L := by
      rintro ⟨s', hs, hL', ⟨V, hV, hcalm⟩ | hI⟩
      · exact .inr (.inr (.inr (.inr ⟨s', fun j hj => (hab j hj).trans (hs j hj), hL',
          .inl ⟨V, hV, (SevenSpan.calm_succ hr hn h2 hFr hcalm hC).1⟩⟩)))
      · exact .inr (.inr (.inr (.inr ⟨s', fun j hj => (hab j hj).trans (hs j hj), hL',
          SevenSpanOdd.inv_step ho hn hc hl' hs hL' hW ns hI hE⟩)))
    rcases hI with h | h | h | h | h
    · exact jv_step (.inl h) C hab hE
    · exact jv_step (.inr (.inl h)) C hab hE
    · exact jv_step (.inr (.inr (.inl h))) C hab hE
    · exact jv_step (.inr (.inr (.inr h))) C hab hE
    · exact tail h

/-- **`SevenSpanOdd.SpanMid`, PROVED**: the bounds of `Span` for odd `n` when the leader starts exactly on the middle column. -/
theorem spanMid : SevenSpanOdd.SpanMid := by
  intro δ hδ w hn ho h2 r hr α c hF hmid lo hi h0 T hC i
  have hα := hF.1
  obtain ⟨hF0, h00⟩ := SevenFirstTargets.start_framed hr hn hF
  obtain ⟨-, e, he⟩ := id hF0
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨l, hl⟩ := SevenLateLooks.leader_at (x := plc r α c 0) hn (fun j => (he j).1) ((base_odd ho).2 rfl)
  have hl0 : (plc r α c 0 l).1 = 0 := by
    obtain ⟨j, hj⟩ := hmid
    rw [← start_at hr] at hj
    by_cases hjl : j = l
    · rw [← hjl]; exact hj
    · exact absurd hj (foll_zero ho hn (fun j => (he j).1) hl hjl)
  have pl : ∀ t j, (plc r α c t j).2 = r.posAt t j 1 / α := fun t j => SevenDrift.unit_height _ _ _ _
  have hL : ∀ j, lo / α ≤ (plc r α c 0 j).2 := fun j => by
    rw [pl, start_at hr, div_le_div_iff_of_pos_right hα]; exact (h0 j).1
  have key := SevenDrift.span_run hδ hr hn h2 hF h0 (D := (palette w.1.col).card + 4 / 5) (by linarith) (T := T)
    (fun t _ ht f hf => SevenFirstTargets.low_of_top hδ hr hn h2 hF (fun i => (h0 i).1) ht (fun s hst => by
      obtain ⟨hls, hI⟩ := jv_run hδ hr hn ho h2 hF0 h00 hl hl0 hL s fun u hu => ht u (by omega)
      obtain ⟨-, e', he'⟩ := id (p2_frame δ hδ w r hr hn h2 α c 0 hF0 s (Nat.zero_le s))
      obtain ⟨g, hg, hh⟩ := hI.top hn
      refine ⟨g, (foll_iff ho hn (fun j => (he' j).1) hls).2 hg, ?_⟩
      rw [pl, le_div_iff₀ hα, sub_mul, div_mul_cancel₀ _ hα.ne'] at hh
      linarith) f hf) hC i
  refine ⟨le_trans ?_ key.1, key.2⟩
  nlinarith

/-- **`Span` for odd `n`**, the text of `SevenQuiet.SpanOdd` word by word: before the first clean state no target is more than
`3 κ + 3` grid units below the start, or more than `κ + 1` above it. -/
theorem spanOdd : ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ lo hi : ℝ, (∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi) →
    ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) → ∀ i,
      lo - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r t i 1 ∧ aimAt r t i 1 ≤ hi + ((palette w.1.col).card + 1) * α :=
  SevenSpanOdd.span_iff_mid.2 spanMid

end states

end SevenSpanMid

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
