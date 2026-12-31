module

public import MobilityMatters.Survey.Separation.Async.SevenLastCrossOld

@[expose] public section

/-!
# Even teams, a last step with several followers under way: the level that the followers read

Hub task 7713, after 7709 (`SevenLastManyOld.lean`) and 7723 (`SevenLastCrossOld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in
the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: C1 and C2 with the true colour
are OPEN.  No case of `SevenLastCrossOld.OldLeft` is closed here.**

## Results

1. **The leader of a kept half is next to the level** (`kept_top`): at most `7/12` under the level `X` that a follower reads.
2. **The level is fixed once every pending follower has looked again** (`level_fixed`), even `n ≥ 8`, true or foreign colours, any number of followers under way.  In case C1 the level can change while old
   targets land.  After that it cannot, as long as followers are called only while all leaders are on their base columns.
3. **What makes C1 does not come back** (`keel_later`): when each pending follower has also been called since the first reading of the fixed level, then at every later reading the two followers `k` and `j`
   that C1 says are missing are there.
4. **From `OldRooted`, more is known in case C** (`over_or_left_root`), even `n ≥ 8`.  With `s₀` the time of `OldRooted` at which no follower has an old target: every pending follower was called after `s₀`; and
   if some follower `f` of a half is pending and another one of this half is exactly on the row `R` of the colour that `g` reads, the leader of the half is under `R` or more than `3/4` above `R` (`lead_apart`).
   For one pending follower this is a step of the proof for case D; here any number may be pending, in both halves.

## Why the level is fixed

Leave out the two readers and, for each leader, one closest follower of its colour (`deep_all`).  At least two followers `p`, `q` are left, and they are exactly on their rows in both views (`Deep.exact`).  If
the level changes, both move from row to row on pending ways.  Let `q` be the one called last.  It read a level at which `p` was exactly on its row.  So `p` goes away from that level, and `q`, with its true
colour, goes towards it; both cannot pass the same two levels in the same order (`no_shift`).  With a foreign colour `q` is `3/4` or more away from that level, and the way of `p` is at most `1/2` long.
`SevenForeignChain.pair_num` has the same comparison for signals of a leader inside.

## Status

`D : Duo` is an admitted run of an even team with its two leaders.  *Calls at home* is `home`: from `t₀` to `T` (in `level_next` to `v'`) a follower is called only while all leaders are on their base columns.
`F : Renewed` at `u` from `t₀`: each follower with a target off its height at `u` looked in `[t₀, u)`.  *Still* is `still`: no follower has an old target at `s₀`.  *Bounds* are `hF : IsFrame`, `hH : Low`,
`hN`, `hJ` (lower bounds for `N`, `J`).

**Calls at home is a hypothesis that is not discharged**: it is not shown for any run from C1 or C2.  Still is a hypothesis of `renewed_of_still` and `lead_apart`; in `over_or_left_root` it is not one, since
`OldRooted` gives such an `s₀`, and `SevenLastCrossOld.lean` proves `OldRooted` at the entries in its list.

| Statement | Hypotheses | Status |
|---|---|---|
| `kept_top` | `K : KeptAt` of `l'` and `ν` at `t`, `hν` (`ν` is a follower), `V : Views` (what `g` reads), `h` (`ν` is not `g`, or the reading is true) | PROVED here, one state |
| **`level_fixed`** | `D`, `8 ≤ n`, `t₀ ≤ u ≤ v`, `F`, Calls at home, `hv` and `V` (`g` is called at `v` and reads `Y`): every call at `v'` with `v ≤ v' ≤ T` reads `Y` | PROVED here, over time |
| **`keel_later`** | the same, with `F' : Renewed` at `v'` from `v`, and `hv'`, `V'` (`g'` is called at `v'`) | PROVED here, over time |
| `level_next` | `D`, `8 ≤ n`, `v < v'`, `t₀ ≤ v`, `F` at `v`, Calls at home, `hv` (leaders on their base columns at `v`), `V`, `V'`, `mid` (all calls from `v` to `v'` read `Y`) | PROVED here, over time |
| `no_shift` | `D`, `p ≠ q` `Deep` followers, their last calls `x < y` before `v` with the leaders on their base columns, both exactly on their rows under `Y` at `v`, and their rows under `Y'` between these and their targets | PROVED here, over time |
| `stays_between` | `D`, a `Deep` follower exactly on its row under `Y` at `v`, its target at most `1/2` off, Calls at home, `mid` | PROVED here, over time |
| `way`, `last_call`, `since_call`, `Renewed.mono` | `D`, and which *Looks* there are; `since_call` also a `Deep` follower called with the leaders on their base columns | PROVED here, over time |
| `closer_one`, `deep_all`, `Deep.exact`, `Deep.look`, `row_close`, `Home.team`, `Deep.at`, `outside`, `two_deep`, `level_one` | one view of an even team; `8 ≤ n` for the last two | PROVED here, one view |
| **`over_or_left_root`** | `D`, `8 ≤ n`, Bounds, `K : OldRooted` at `s`, `hE` (`SevenLastPending.leftEpochs` epochs from `s` to `T`): over, or `RootLeft` | PROVED here, over time; what `RootLeft` leaves is OPEN |
| `lead_apart` | `O : Opn` (`D`, a frame, not over up to `T`), `s₀ ≤ t ≤ T`, Still, `JK` (`Indoors` and `LooseOrder` from `s₀` to `t`), `first` (no last step from `s₀` to `t`, `t` not counted), `V` (what `g` reads at `t`), `hf`, `old` (`f` in the half of `l'` is pending), `hk`, `kf`, `k0` (`k` is another one of the half, exactly on the row) | PROVED here, over time, from `SevenLastCrossLow.lead_not_flat` |
| `renewed_of_still` | `D`, Still, `s₀ ≤ t` | PROVED here, over time |
| `height_ne` | `D`, `hi` (`i` is a follower), `old` (its target is not its place) | PROVED here, one state |
| `Btw.mix`, `btw_near`, `way_short` | numbers | PROVED here |
| `Btw`, `Deep`, `Home`, `Renewed`, `RootLeft` | | DEFINED |
| C1; C2 with the true colour | | OPEN, also from `OldRooted` |

**Not covered here.**

* **C1 in full.**  Calls at home is a hypothesis, and it is not shown for a run from C1.  By hand, not in Lean: from a state of C1 a service can begin while old targets are still pending, and then a leader goes
  inside and calls from there (note of 29 Dec 2026 on task 7713).  What follows such a service is not bounded.  `OldRooted` gives `Renewed` from `s₀`, but the calls after `s₀` and before the last step come from
  leaders inside, so Calls at home fails there.
* **From a fixed level to the end of the start**, also without a service: a later true reading, a later foreign reading, a leader whose target is off its base column, or no later reading at all.
* **C2 with the true colour**, also when both halves are `FitAt`, so that one follower in each half is pending.  By hand, not in Lean, no run given: the argument of `SevenLastCrossTrue.over_of_true_high` needs a
  high leader that no final view brings down to `R`.  If both leaders have the colour `a` of the row and both pending followers have the other colour, nothing excludes such a view before they land.
* Cases A and B; case D from a `LooseOrder` that is not `OldRooted`; `n = 6` (there are too few followers beside the readers); odd teams; the correctness of the whole program and the headline row.

No run that is never over is excluded, and none is given.  No simulation and no search was run for this file; all statements are proofs.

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

namespace SevenLastManyTrue

open SevenSpan (plc tgt)
open SevenLastFalls (Views gap_eq)
open SevenLooseHalves (KeptAt)
open SevenMixed (Duo Turn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (look_read rk_close)
open SevenLastTwoOld (offRows mem_off keel_of_three)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b' X d : ℝ} {l' g ν : Fin w.1.n} {a : Fin w.1.m} {t : ℕ}

/-- **The leader of a kept half is next to the level**: place and target are at most `7/12` under the level `X` that a follower `g` reads, if the nearest follower `ν` of the half is not `g`, or `g` reads its
true colour. -/
theorem kept_top (K : KeptAt r α c b' l' ν d t) (hν : Foll w.1.n (plc r α c t ν).1) (V : Views w.1.col (plc r α c t) g a X) (h : ν ≠ g ∨ a = w.1.col g) :
    X - 7 / 12 ≤ (plc r α c t l').2 ∧ X - 7 / 12 ≤ (tgt r α c t l').2 := by
  have near : -(1 / 4) ≤ (plc r α c t ν).2 + rk (palette w.1.col) (w.1.col ν) + 1 / 2 - X := by
    by_cases hg : ν = g
    · have h1 := (abs_le.1 V.own.1).1
      rw [h.resolve_left fun h' => h' hg] at h1
      rw [hg]
      unfold row at h1
      linarith
    · have h1 := (abs_le.1 (V.others ν hg hν).1).1
      rw [gap_eq] at h1
      exact h1
  obtain ⟨h2, h3, -⟩ := K
  have e : SevenSeenService.below w.1.col ν = rk (palette w.1.col) (w.1.col ν) + 1 / 2 := rfl
  rw [e] at h2 h3
  constructor <;> linarith

/-! ## The level does not change once all pending followers have looked again -/

/-- `y` is between `x` and `z` (as `SevenForeignChain.Btw`, which is not in the import closure). -/
def Btw (x y z : ℝ) : Prop := (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x)

theorem Btw.mix {u v z β : ℝ} (h : Btw u v z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Btw u (v + β * (z - v)) z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨by nlinarith, by nlinarith⟩
  · exact .inr ⟨by nlinarith, by nlinarith⟩

theorem btw_near {u v z A : ℝ} (h1 : |u - A| ≤ 1 / 4) (h2 : |z - A| ≤ 1 / 4) (h : Btw u v z) : |v - A| ≤ 1 / 4 := by
  rw [abs_le] at *
  rcases h with h | h <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h.1, h.2]

theorem way_short {u v v' z A : ℝ} (h1 : |u - A| ≤ 1 / 4) (h2 : |z - A| ≤ 1 / 4) (h : Btw u v z) (h' : Btw v v' z) : |v' - v| ≤ 1 / 2 := by
  have h3 := abs_le.1 (btw_near h1 h2 h)
  have h4 := abs_le.1 (btw_near (btw_near h1 h2 h) h2 h')
  exact abs_le.2 ⟨by linarith [h3.2, h4.1], by linarith [h3.1, h4.2]⟩

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β β' ρ : ℝ} {p p' g g' i : Fin n} {z : ℝ × ℝ}

/-- For each leader of its colour, `i` has a follower of this colour outside `M` that is closer to the base of the leader. -/
def Deep (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (M : Finset (Fin n)) (i : Fin n) : Prop :=
  ∀ β q, Leads x β q → col q = col i → ∃ k, k ∉ M ∧ Foll n (x k).1 ∧ col k = col i ∧ |(x k).1 - β| < |(x i).1 - β|

/-- For one base, one follower `k` is enough as the closer one for all others beside `g` and `g'`. -/
theorem closer_one (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (g g' : Fin n) :
    ∃ k, ∀ i, i ≠ g → i ≠ g' → i ≠ k → Foll n (x i).1 → col p = col i → k ≠ g ∧ k ≠ g' ∧ Foll n (x k).1 ∧ col k = col i ∧ |(x k).1 - β| < |(x i).1 - β| := by
  by_cases hne : (Finset.univ.filter fun i => i ≠ g ∧ i ≠ g' ∧ Foll n (x i).1 ∧ col p = col i).Nonempty
  · obtain ⟨k, hk, H⟩ := Finset.exists_min_image _ (fun i => |(x i).1 - β|) hne
    obtain ⟨k1, k2, k3, k4⟩ := (Finset.mem_filter.1 hk).2
    refine ⟨k, fun i h1 h2 h3 h4 h5 => ⟨k1, k2, k3, k4.symm.trans h5, lt_of_le_of_ne (H i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h4, h5⟩)) fun h' => ?_⟩⟩
    exact h3 (h.foll_inj h4 k3 (dist_one ho hp.1 (h.onCol h4) (h.onCol k3) h'.symm))
  · exact ⟨g, fun i h1 h2 _ h4 h5 => absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h4, h5⟩⟩ hne⟩

/-- **All followers but `g`, `g'` and two others are `Deep`**, whatever set `M` without these two is taken. -/
theorem deep_all (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hp' : Leads x β' p') (th : ∀ b q, Leads x b q → (b = β ∧ q = p) ∨ (b = β' ∧ q = p'))
    (g g' : Fin n) : ∃ k k', ∀ i, i ∉ ({g, g', k, k'} : Finset (Fin n)) → Foll n (x i).1 → ∀ M : Finset (Fin n), (∀ j ∈ M, j = g ∨ j = g' ∨ (j ≠ k ∧ j ≠ k')) →
      Deep x col M i := by
  obtain ⟨k, hk⟩ := closer_one (col := col) h ho hp g g'
  obtain ⟨k', hk'⟩ := closer_one (col := col) h ho hp' g g'
  refine ⟨k, k', fun i hi hf M hM β₀ q hq hc => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  rcases th β₀ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hk i hi.1 hi.2.1 hi.2.2.1 hf hc
    refine ⟨k, fun hm => ?_, h3, h4, h5⟩
    rcases hM k hm with h | h | h
    exacts [h1 h, h2 h, h.1 rfl]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hk' i hi.1 hi.2.1 hi.2.2.2 hf hc
    refine ⟨k', fun hm => ?_, h3, h4, h5⟩
    rcases hM k' hm with h | h | h
    exacts [h1 h, h2 h, h.2 rfl]

/-- A `Deep` follower is exactly on its row under the level that another follower reads. -/
theorem Deep.exact {M : Finset (Fin n)} (A : Deep x col M i) (hg : g ∈ M) (V : Views col x g a' X') (ne : i ≠ g) (hi : Foll n (x i).1) : (x i).2 = rowOf col X' i := by
  by_contra h0
  obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others i ne hi).2 (sub_ne_zero.2 h0)
  obtain ⟨k, kM, hk, kc, hlt⟩ := A β p hp hc
  exact absurd (H k (fun h => kM (h ▸ hg)) hk kc) (not_le.2 hlt)

/-- **A look of a `Deep` follower**: place and target are near the row of the colour that it takes for its own, and with its true colour the target is between its place and its row. -/
theorem Deep.look {M : Finset (Fin n)} (A : Deep x col M i) (hg : i ∈ M) (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z)
    (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ |(x i).2 - row X (rk (palette col) a)| ≤ 1 / 4 ∧ |z.2 - row X (rk (palette col) a)| ≤ 1 / 4 ∧
      (a = col i → Btw (x i).2 z.2 (rowOf col X i)) := by
  rcases look_read h ho hi hT home with h1 | ⟨a, X, V, β, s, b0, b1, hz, hs, hc⟩
  · exact .inl h1
  refine .inr ⟨a, X, V, V.own.1, ?_, fun ha => ?_⟩
  · obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    rw [hz]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · have s0 : s = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hpc, H⟩ := hc h0
      obtain ⟨k, kM, hk, kc, hlt⟩ := A β p hp (hpc.trans ha)
      exact absurd (H k (fun h => kM (h ▸ hg)) hk (kc.trans ha.symm)) (not_le.2 hlt)
    subst ha
    rw [hz, s0, add_zero]
    show Btw _ _ (row X _)
    rcases le_total (x i).2 (row X (rk (palette col) (col i))) with h3 | h3
    · exact .inl ⟨by nlinarith, by nlinarith⟩
    · exact .inr ⟨by nlinarith, by nlinarith⟩

/-- Two colours of the team are one colour if their rows are less than `1` apart. -/
theorem row_close {a c : Fin m} (ha : a ∈ palette col) (hc : c ∈ palette col) (h : |row X (rk (palette col) a) - row X (rk (palette col) c)| < 1) : a = c := by
  refine rk_close ha hc ?_
  unfold row at h
  rw [abs_lt] at h ⊢
  constructor <;> linarith [h.1, h.2]

end view

section level

variable {b : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i j p q : Fin w.1.n} {u v v' t₀ : ℕ} {Y Y' : ℝ} {M : Finset (Fin w.1.n)} {g' : Fin w.1.n} {a' : Fin w.1.m}

/-- All leaders are on their base columns. -/
def Home (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop := ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β

theorem Home.team (D : Duo r α c e b b' l l') (h : Home r α c t) : Team (plc r α c t) w.1.col e :=
  SevenLoosePending.team_le D fun β p hp => by rw [h β p hp, SevenOver.offs_self]

/-- `Deep` speaks about columns only. -/
theorem Deep.at (D : Duo r α c e b b' l l') (h : Home r α c t) (A : Deep (plc r α c t) w.1.col M i) (hi : Inner w.1.n (plc r α c t i).1) (t' : ℕ) :
    Deep (plc r α c t') w.1.col M i := fun β q hq hc => by
  have hq' : Leads (plc r α c t) β q := by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [D.lead t, D.lead' t]
  obtain ⟨k, k1, k2, k3, k4⟩ := A β q hq' hc
  have hk := inner_of (h.team D) k2
  exact ⟨k, k1, (D.inner t' hk).foll, k3, by rw [D.column t' hk, D.column t' hi]; exact k4⟩

/-- Without a *Look* the target stays, and the place is on its way to it. -/
theorem way (D : Duo r α c e b b' l l') (uv : u ≤ v) (quiet : ∀ x, u ≤ x → x < v → ¬ r.Looks x i) :
    tgt r α c v i = tgt r α c u i ∧ Btw (plc r α c u i).2 (plc r α c v i).2 (tgt r α c u i).2 := by
  induction v, uv using Nat.le_induction with
  | base => exact ⟨rfl, (le_total _ _).imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩⟩
  | succ v uv ih =>
    obtain ⟨h1, h2⟩ := ih fun x h3 h4 => quiet x h3 (by omega)
    rcases D.one v i with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
    · refine ⟨e2.trans h1, ?_⟩
      rw [e1, h1]
      exact h2.mix b0 b1
    · exact absurd h (quiet v uv (by omega))

/-- **The last call of a pending follower**, if it looked at all since `t₀`. -/
theorem last_call (D : Duo r α c e b b' l l') (hi : Inner w.1.n (plc r α c v i).1) (h : ∃ x, t₀ ≤ x ∧ x < v ∧ r.Looks x i)
    (pend : (tgt r α c v i).2 ≠ (plc r α c v i).2) : ∃ x, t₀ ≤ x ∧ x < v ∧ SevenLooseCut.Called r α c x i ∧ ∀ y, x < y → y < v → ¬ r.Looks y i := by
  obtain ⟨x, hx, H⟩ := Finset.exists_max_image ((Finset.range v).filter fun x => t₀ ≤ x ∧ r.Looks x i) id
    (by obtain ⟨x, h1, h2, h3⟩ := h; exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, h1, h3⟩⟩)
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
  have h1 := Finset.mem_range.1 h1
  have qu : ∀ y, x < y → y < v → ¬ r.Looks y i := fun y h4 h5 h6 =>
    absurd (H y (Finset.mem_filter.2 ⟨Finset.mem_range.2 h5, by omega, h6⟩)) (not_le.2 h4)
  refine ⟨x, h2, h1, ⟨D.inner x hi, h3, fun h4 => pend ?_⟩, qu⟩
  obtain ⟨h5, h6⟩ := way D (u := x + 1) (v := v) (by omega) fun y h7 h8 => qu y (by omega) h8
  rw [h4, (D.look h3).2.1] at h6
  rw [h5, h4]
  rcases h6 with h6 | h6
  · exact le_antisymm h6.1 h6.2
  · exact le_antisymm h6.1 h6.2

/-- **The way of a `Deep` follower since its last call**: place at the call, place now and target. -/
theorem since_call (D : Duo r α c e b b' l l') (hx : u < v) (hc : SevenLooseCut.Called r α c u i) (home : Home r α c u) (A : Deep (plc r α c u) w.1.col M i) (hM : i ∈ M)
    (qu : ∀ y, u < y → y < v → ¬ r.Looks y i) : ∃ a X, Views w.1.col (plc r α c u) i a X ∧ |(plc r α c u i).2 - row X (rk (palette w.1.col) a)| ≤ 1 / 4 ∧
      |(tgt r α c v i).2 - row X (rk (palette w.1.col) a)| ≤ 1 / 4 ∧ (a = w.1.col i → Btw (plc r α c u i).2 (tgt r α c v i).2 (rowOf w.1.col X i)) ∧
      ∀ y, u ≤ y → y ≤ v → Btw (plc r α c u i).2 (plc r α c y i).2 (tgt r α c v i).2 ∧ Btw (plc r α c y i).2 (plc r α c v i).2 (tgt r α c v i).2 := by
  obtain ⟨hi, hl, hne⟩ := hc
  obtain ⟨-, e1, hT⟩ := D.look hl
  have e0 : tgt r α c v i = tgt r α c (u + 1) i := (way D (by omega) fun y h1 h2 => qu y (by omega) h2).1
  rcases A.look hM (home.team D) D.even hi.foll hT home with h | ⟨a, X, V, h1, h2, h3⟩
  · exact absurd h hne
  have all : ∀ y, u < y → y ≤ v → tgt r α c y i = tgt r α c v i ∧ Btw (plc r α c u i).2 (plc r α c y i).2 (tgt r α c v i).2 ∧
      Btw (plc r α c y i).2 (plc r α c v i).2 (tgt r α c v i).2 := fun y h4 h5 => by
    obtain ⟨h6, h7⟩ := way D (u := u + 1) (v := y) (by omega) fun z h8 h9 => qu z (by omega) (by omega)
    obtain ⟨h8, h9⟩ := way D (u := y) (v := v) h5 fun z h10 h11 => qu z (by omega) h11
    rw [e1, ← e0] at h7
    rw [← h8] at h9
    exact ⟨h8.symm, h7, h9⟩
  refine ⟨a, X, V, h1, e0 ▸ h2, fun h => e0 ▸ h3 h, fun y h4 h5 => ?_⟩
  rcases h4.eq_or_lt with rfl | h4
  · obtain ⟨-, h6, -⟩ := all v hx le_rfl
    exact ⟨(le_total _ _).imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩, h6⟩
  · exact (all y h4 h5).2

/-- **From a row to the target and back**: at `v` the `Deep` follower `i` is exactly on its row under `Y`, with a target at most `1/2` off; while all calls read the level `Y`, its place stays between this row
and this target. -/
theorem stays_between (D : Duo r α c e b b' l l') (hi : Inner w.1.n (plc r α c v i).1) (A : ∀ x, Deep (plc r α c x) w.1.col M i) (hM : i ∈ M) (h0 : (plc r α c v i).2 = rowOf w.1.col Y i)
    (h1 : |(tgt r α c v i).2 - rowOf w.1.col Y i| ≤ 1 / 2) (vv : v ≤ v') (home : ∀ x, v ≤ x → x < v' → ∀ j, SevenLooseCut.Called r α c x j → Home r α c x)
    (mid : ∀ x, v ≤ x → x < v' → ∀ j a X, SevenLooseCut.Called r α c x j → Views w.1.col (plc r α c x) j a X → X = Y) :
    Btw (rowOf w.1.col Y i) (plc r α c v' i).2 (tgt r α c v i).2 ∧ Btw (rowOf w.1.col Y i) (tgt r α c v' i).2 (tgt r α c v i).2 := by
  induction v', vv using Nat.le_induction with
  | base =>
    rw [h0]
    exact ⟨(le_total _ _).imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩, (le_total _ _).imp (fun h => ⟨h, le_rfl⟩) fun h => ⟨le_rfl, h⟩⟩
  | succ y vy ih =>
    obtain ⟨k1, k2⟩ := ih (fun x h2 h3 => home x h2 (by omega)) fun x h2 h3 => mid x h2 (by omega)
    rcases D.one y i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, k2⟩
      show Btw _ ((plc r α c y i).2 + β * ((tgt r α c y i).2 - (plc r α c y i).2)) _
      rcases k1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases k2 with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
        first
          | exact .inl ⟨by nlinarith, by nlinarith⟩
          | exact .inr ⟨by nlinarith, by nlinarith⟩
    · rw [e1]
      refine ⟨k1, ?_⟩
      by_cases hne : tgt r α c (y + 1) i = plc r α c y i
      · rw [hne]; exact k1
      have hi' := D.inner y hi
      have hC : SevenLooseCut.Called r α c y i := ⟨hi', hl, hne⟩
      have hH := home y vy (by omega) i hC
      rcases (A y).look hM (hH.team D) D.even hi'.foll hT hH with h | ⟨a, X, V, h2, h3, h4⟩
      · exact absurd h hne
      obtain rfl := mid y vy (by omega) i a X hC V
      have near : |(plc r α c y i).2 - rowOf w.1.col X i| ≤ 1 / 2 := by
        rw [abs_le] at h1 ⊢
        rcases k1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> constructor <;> linarith [h1.1, h1.2]
      have ha : a = w.1.col i := row_close (X := X) V.mem (mem_palette _ _) (by
        change |(plc r α c y i).2 - row X (rk (palette w.1.col) (w.1.col i))| ≤ 1 / 2 at near
        rw [abs_le] at h2 near
        rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, near.1, near.2])
      have h5 := h4 ha
      rcases k1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases h5 with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
        first
          | exact .inl ⟨by linarith, by linarith⟩
          | exact .inr ⟨by linarith, by linarith⟩

/-- **Two pending followers cannot both change their level.**  `q` was called after `p`, and read a level at which `p` was exactly on its row. -/
theorem no_shift (D : Duo r α c e b b' l l') (hp : Inner w.1.n (plc r α c v p).1) (ne : p ≠ q)
    (Ap : ∀ x, Deep (plc r α c x) w.1.col M p) (Aq : ∀ x, Deep (plc r α c x) w.1.col M q) (pM : p ∈ M) (qM : q ∈ M) {x y : ℕ} (xy : x < y) (yv : y < v)
    (cp : SevenLooseCut.Called r α c x p) (cq : SevenLooseCut.Called r α c y q) (hx : Home r α c x) (hy : Home r α c y)
    (qp : ∀ z, x < z → z < v → ¬ r.Looks z p) (qq : ∀ z, y < z → z < v → ¬ r.Looks z q)
    (p0 : (plc r α c v p).2 = rowOf w.1.col Y p) (q0 : (plc r α c v q).2 = rowOf w.1.col Y q)
    (p1 : Btw (rowOf w.1.col Y p) (rowOf w.1.col Y' p) (tgt r α c v p).2) (q1 : Btw (rowOf w.1.col Y q) (rowOf w.1.col Y' q) (tgt r α c v q).2) : Y' = Y := by
  obtain ⟨a, X, -, a1, a2, -, a3⟩ := since_call D (xy.trans yv) cp hx (Ap x) pM qp
  obtain ⟨a', X', V, c1, c2, c3, c4⟩ := since_call D yv cq hy (Aq y) qM qq
  obtain ⟨a4, a5⟩ := a3 y xy.le yv.le
  have c5 := (c4 v yv.le le_rfl).1
  have ex := (Ap y).exact qM V ne (D.inner y hp).foll
  rw [ex, p0] at a5
  rw [ex] at a4
  rw [q0] at c5
  have eq : ∀ (Z : ℝ) i, rowOf w.1.col Z i = Z - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := fun _ _ => rfl
  by_cases ha : a' = w.1.col q
  · have c6 := c3 ha
    rw [eq] at *
    simp only [eq] at *
    rcases a5 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases c5 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases c6 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases p1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases q1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · refine absurd (row_close (X := X') V.mem (mem_palette _ _) ?_) ha
    have h1 := way_short a1 a2 a4 a5
    have h2 := btw_near c1 c2 c5
    simp only [eq] at h1 h2
    unfold row at h2 ⊢
    rw [abs_le] at h1 h2
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Each follower that has an old target at `v` looked since `t₀`. -/
def Renewed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t₀ v : ℕ) : Prop :=
  ∀ i, Inner w.1.n (plc r α c v i).1 → (tgt r α c v i).2 ≠ (plc r α c v i).2 → ∃ x, t₀ ≤ x ∧ x < v ∧ r.Looks x i

theorem Renewed.mono (D : Duo r α c e b b' l l') (F : Renewed r α c t₀ u) (tu : t₀ ≤ u) (uv : u ≤ v) : Renewed r α c t₀ v := fun i hi pend => by
  by_contra hno
  push Not at hno
  have hr : (tgt r α c u i).2 = (plc r α c u i).2 := by
    by_contra h
    obtain ⟨x, h1, h2, h3⟩ := F i (D.inner u hi) h
    exact hno x h1 (by omega) h3
  obtain ⟨h1, h2⟩ := way D uv fun x h3 h4 => hno x (by omega) h4
  rw [hr] at h2
  apply pend
  rw [h1, hr]
  rcases h2 with h2 | h2
  · exact le_antisymm h2.1 h2.2
  · exact le_antisymm h2.1 h2.2

/-- Followers that are neither in `N` nor leaders: at least three if `N` has at most three members, at least two if it has four. -/
theorem outside (D : Duo r α c e b b' l l') (N : Finset (Fin w.1.n)) {k : ℕ} (hk : N.card + k + 2 ≤ w.1.n) :
    ∃ S : Finset (Fin w.1.n), S.card = k ∧ ∀ i ∈ S, i ∉ N ∧ Inner w.1.n (plc r α c t i).1 := by
  have h1 : (N ∪ {l, l'}).card ≤ N.card + 2 := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
  have h2 : k ≤ ((N ∪ {l, l'})ᶜ).card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h2
  refine ⟨S, hc, fun i hi => ?_⟩
  have h3 := Finset.mem_compl.1 (hS hi)
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h3
  refine ⟨h3.1, fun β hβ hw => ?_⟩
  rcases D.third (t := t) ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
  exacts [h3.2.1 h, h3.2.2 h]

/-- **Two `Deep` followers beside two readers**, `n ≥ 8`. -/
theorem two_deep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h : Home r α c v) (g g' : Fin w.1.n) : ∃ p q, p ≠ q ∧ p ≠ g ∧ p ≠ g' ∧ q ≠ g ∧ q ≠ g' ∧
    Inner w.1.n (plc r α c v p).1 ∧ Inner w.1.n (plc r α c v q).1 ∧ ∀ x, Deep (plc r α c x) w.1.col {g, g', p, q} p ∧ Deep (plc r α c x) w.1.col {g, g', p, q} q := by
  obtain ⟨k, k', H⟩ := deep_all (col := w.1.col) (h.team D) D.even (D.lead v) (D.lead' v) (fun _ _ => D.third) g g'
  obtain ⟨S, hS, hN⟩ := outside (t := v) D {g, g', k, k'} (k := 2) (by have := Finset.card_le_four (a := g) (b := g') (c := k) (d := k'); omega)
  obtain ⟨p, q, ne, rfl⟩ := Finset.card_eq_two.1 hS
  obtain ⟨p1, p2⟩ := hN p (by simp)
  obtain ⟨q1, q2⟩ := hN q (by simp)
  have hM : ∀ j ∈ ({g, g', p, q} : Finset (Fin w.1.n)), j = g ∨ j = g' ∨ (j ≠ k ∧ j ≠ k') := fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj p1 q1
    rcases hj with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr p1.2.2), .inr (.inr q1.2.2)]
  have Ap := H p p1 p2.foll _ hM
  have Aq := H q q1 q2.foll _ hM
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at p1 q1
  exact ⟨p, q, ne, p1.1, p1.2.1, q1.1, q1.2.1, p2, q2, fun x => ⟨Ap.at D h p2 x, Aq.at D h q2 x⟩⟩

/-- One view has one level. -/
theorem level_one (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h : Home r α c v) (V : Views w.1.col (plc r α c v) g a Y) (V' : Views w.1.col (plc r α c v) g a' Y') : Y' = Y := by
  obtain ⟨p, q, -, pg, -, -, -, hp, -, A⟩ := two_deep D n8 h g g
  have h1 := (A v).1.exact (by simp) V pg hp.foll
  have h2 := (A v).1.exact (by simp) V' pg hp.foll
  rw [h1] at h2
  unfold rowOf row at h2
  linarith

/-- **The next reading has the same level.** -/
theorem level_next (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (vv : v < v') (F : Renewed r α c t₀ v)
    (home : ∀ x, t₀ ≤ x → x ≤ v' → ∀ j, SevenLooseCut.Called r α c x j → Home r α c x) (tv : t₀ ≤ v) (hv : Home r α c v)
    (V : Views w.1.col (plc r α c v) g a Y) (V' : Views w.1.col (plc r α c v') g' a' Y')
    (mid : ∀ x, v ≤ x → x < v' → ∀ j a X, SevenLooseCut.Called r α c x j → Views w.1.col (plc r α c x) j a X → X = Y) : Y' = Y := by
  obtain ⟨p, q, ne, pg, pg', qg, qg', hp, hq, A⟩ := two_deep D n8 hv g g'
  have key : ∀ i, i ≠ g → i ≠ g' → i ∈ ({g, g', p, q} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c v i).1 → (∀ x, Deep (plc r α c x) w.1.col {g, g', p, q} i) →
      (plc r α c v i).2 = rowOf w.1.col Y i ∧ (Y' = Y ∨ (∃ x, t₀ ≤ x ∧ x < v ∧ SevenLooseCut.Called r α c x i ∧ ∀ y, x < y → y < v → ¬ r.Looks y i) ∧
        Btw (rowOf w.1.col Y i) (rowOf w.1.col Y' i) (tgt r α c v i).2) := fun i h1 h2 h3 hi Ai => by
    have e0 := (Ai v).exact (by simp) V h1 hi.foll
    have e1 := (Ai v').exact (by simp) V' h2 (D.inner v' hi).foll
    refine ⟨e0, ?_⟩
    by_cases pend : (tgt r α c v i).2 = (plc r α c v i).2
    · left
      have h4 := (stays_between D hi Ai h3 e0 (by rw [pend, e0, sub_self, abs_zero]; norm_num) vv.le (fun x h4 h5 => home x (by omega) h5.le) mid).1
      rw [pend, e0, e1] at h4
      unfold rowOf row at h4
      rcases h4 with h4 | h4 <;> linarith [h4.1, h4.2]
    · right
      obtain ⟨x, x1, x2, x3, x4⟩ := last_call D hi (F i hi pend) pend
      refine ⟨⟨x, x1, x2, x3, x4⟩, ?_⟩
      obtain ⟨a₀, X₀, -, s1, s2, -, s3⟩ := since_call D x2 x3 (home x x1 (by omega) i x3) (Ai x) h3 x4
      have s4 := (s3 v x2.le le_rfl).1
      have near : |(tgt r α c v i).2 - rowOf w.1.col Y i| ≤ 1 / 2 := by
        rw [e0] at s4
        rw [abs_le] at s1 s2 ⊢
        rcases s4 with s4 | s4 <;> constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s4.1, s4.2]
      have h4 := (stays_between D hi Ai h3 e0 near vv.le (fun x h4 h5 => home x (by omega) h5.le) mid).1
      rwa [e1] at h4
  obtain ⟨p0, p1⟩ := key p pg pg' (by simp) hp fun x => (A x).1
  obtain ⟨q0, q1⟩ := key q qg qg' (by simp) hq fun x => (A x).2
  rcases p1 with h | ⟨⟨x, x1, x2, x3, x4⟩, p1⟩
  · exact h
  rcases q1 with h | ⟨⟨y, y1, y2, y3, y4⟩, q1⟩
  · exact h
  have hx := home x x1 (by omega) p x3
  have hy := home y y1 (by omega) q y3
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · exact no_shift D hp ne (fun z => (A z).1) (fun z => (A z).2) (by simp) (by simp) h y2 x3 y3 hx hy x4 y4 p0 q0 p1 q1
  · exact absurd (SevenNoSink.looks_same x3.2.1 y3.2.1) ne
  · exact no_shift D hq ne.symm (fun z => (A z).2) (fun z => (A z).1) (by simp) (by simp) h x2 y3 x3 hy hx y4 x4 q0 p0 q1 p1

/-- **The level is fixed once every pending follower has looked again**, even `n ≥ 8`.  From `t₀` on followers are called only while all leaders are on their base columns; at `u` each follower with an old
target looked since `t₀`.  Then all calls from `u` on read one level, true colour or not. -/
theorem level_fixed (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tu : t₀ ≤ u) (F : Renewed r α c t₀ u) {T : ℕ}
    (home : ∀ x, t₀ ≤ x → x ≤ T → ∀ j, SevenLooseCut.Called r α c x j → Home r α c x) (uv : u ≤ v) (hv : SevenLooseCut.Called r α c v g)
    (V : Views w.1.col (plc r α c v) g a Y) : ∀ v', v ≤ v' → v' ≤ T → ∀ g' a' Y', SevenLooseCut.Called r α c v' g' → Views w.1.col (plc r α c v') g' a' Y' → Y' = Y := by
  intro v'
  induction v' using Nat.strong_induction_on with
  | _ v' ih =>
    intro h1 h2 g' a' Y' hC V'
    have hH := home v (tu.trans uv) (h1.trans h2) g hv
    rcases h1.eq_or_lt with rfl | h1
    · obtain rfl := SevenNoSink.looks_same hv.2.1 hC.2.1
      exact level_one D n8 hH V V'
    · exact level_next D n8 h1 (F.mono D tu uv) (fun x h3 h4 => home x h3 (h4.trans h2)) (tu.trans uv) hH V V' fun x h3 h4 j a X h5 h6 => ih x h4 h3 (by omega) j a X h5 h6

/-- **C1 does not come back**: with the level fixed, and every pending follower called since the first reading `v` of it, at any later reading `v'` the followers `k` and `j` of
`SevenLastTwoOld.RemainsMany` are there. -/
theorem keel_later (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tu : t₀ ≤ u) (F : Renewed r α c t₀ u) {T : ℕ}
    (home : ∀ x, t₀ ≤ x → x ≤ T → ∀ j, SevenLooseCut.Called r α c x j → Home r α c x) (uv : u ≤ v) (hv : SevenLooseCut.Called r α c v g)
    (V : Views w.1.col (plc r α c v) g a Y) (vv : v ≤ v') (vT : v' ≤ T) (F' : Renewed r α c v v') (hv' : SevenLooseCut.Called r α c v' g')
    (V' : Views w.1.col (plc r α c v') g' a' Y') :
    ∃ k j, k ∉ offRows r α c Y' v' ∧ Inner w.1.n (plc r α c v' k).1 ∧ tgt r α c v' k = plc r α c v' k ∧ ¬ SevenLastPending.First (offRows r α c Y' v') w.1.col (plc r α c v') k ∧
      j ∉ offRows r α c Y' v' ∧ Inner w.1.n (plc r α c v' j).1 ∧ j ≠ k := by
  have lev := level_fixed D n8 tu F home uv hv V
  obtain rfl := lev v' vv vT g' a' Y' hv' V'
  have hH := home v' (by omega) vT g' hv'
  obtain ⟨k, k', H⟩ := deep_all (col := w.1.col) (hH.team D) D.even (D.lead v') (D.lead' v') (fun _ _ => D.third) g' g'
  obtain ⟨S, hS, hN⟩ := outside (t := v') D {g', g', k, k'} (k := 3) (by
    have : ({g', g', k, k'} : Finset (Fin w.1.n)).card ≤ 3 := by rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_three
    omega)
  obtain ⟨p, q, s, pq, ps, qs, rfl⟩ := Finset.card_eq_three.1 hS
  have hcy : Settle.Cells (tgt r α c v') e := fun j => ((D.stay v').2 j).2
  have good : ∀ i ∈ ({p, q, s} : Finset (Fin w.1.n)), i ∉ offRows r α c Y' v' ∧ Inner w.1.n (plc r α c v' i).1 ∧ tgt r α c v' i = plc r α c v' i := fun i hi => by
    obtain ⟨i1, i2⟩ := hN i hi
    have hM : ∀ j ∈ ({g', i} : Finset (Fin w.1.n)), j = g' ∨ j = g' ∨ (j ≠ k ∧ j ≠ k') := fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj i1
      rcases hj with rfl | rfl
      exacts [.inl rfl, .inr (.inr i1.2.2)]
    have Ai := fun x => (H i i1 i2.foll _ hM).at D hH i2 x
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at i1
    have e0 := (Ai v').exact (by simp) V' i1.1 i2.foll
    have rest : (tgt r α c v' i).2 = (plc r α c v' i).2 := by
      by_contra pend
      obtain ⟨x, x1, x2, x3, x4⟩ := last_call D i2 (F' i i2 pend) pend
      obtain ⟨a₀, X₀, W, s1, s2, s3, s4⟩ := since_call D x2 x3 (home x (by omega) (by omega) i x3) (Ai x) (by simp) x4
      obtain rfl := (lev x x1 (by omega) i a₀ X₀ x3 W)
      have s5 := (s4 v' x2.le le_rfl).1
      rw [e0] at s5 pend
      by_cases ha : a₀ = w.1.col i
      · have s6 := s3 ha
        apply pend
        rcases s5 with s5 | s5 <;> rcases s6 with s6 | s6 <;> linarith [s5.1, s5.2, s6.1, s6.2]
      · refine ha (row_close (X := X₀) W.mem (mem_palette _ _) ?_)
        change Btw _ (row X₀ (rk (palette w.1.col) (w.1.col i))) _ at s5
        rw [abs_le] at s1 s2
        rw [abs_lt]
        rcases s5 with s5 | s5 <;> constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s5.1, s5.2]
    refine ⟨fun h => ?_, i2, Prod.ext ((Settle.inner_at D.n5 hcy (Settle.same_inner D.n5 (D.cells v') hcy i2)).trans (Settle.inner_at D.n5 (D.cells v') i2).symm) rest⟩
    have h1 := (mem_off.1 h).2
    rw [rest, e0, sub_self, abs_zero] at h1
    norm_num at h1
  obtain ⟨k₀, j, h1, h2, h3, h4, h5, h6, h7⟩ := keel_of_three (Q := fun i => tgt r α c v' i = plc r α c v' i) (col := w.1.col) (hH.team D) D.even
    (good p (by simp)) (good q (by simp)) (good s (by simp)) pq.symm ps.symm qs.symm
  exact ⟨k₀, j, h1, h2, h3, h4, h5, h6, h7⟩

/-! ## From `OldRooted` -/

variable {H : ℝ} {s s₀ t T J N : ℕ} {f k : Fin w.1.n} {β : ℝ}

/-- **From a time at which no follower has an old target, every pending follower has looked.** -/
theorem renewed_of_still (D : Duo r α c e b b' l l') (still : ∀ i, Inner w.1.n (plc r α c s₀ i).1 → tgt r α c s₀ i = plc r α c s₀ i) (st : s₀ ≤ t) :
    Renewed r α c s₀ t :=
  Renewed.mono D (fun i hi pend => absurd (by rw [still i hi]) pend) le_rfl st

/-- A follower whose target is not its place has its target at another height. -/
theorem height_ne (D : Duo r α c e b b' l l') (hi : Inner w.1.n (plc r α c t i).1) (old : tgt r α c t i ≠ plc r α c t i) : (tgt r α c t i).2 ≠ (plc r α c t i).2 := fun h => by
  have hcy : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  exact old (Prod.ext ((Settle.inner_at D.n5 hcy (Settle.same_inner D.n5 (D.cells t) hcy hi)).trans (Settle.inner_at D.n5 (D.cells t) hi).symm) h)

/-- **The leader of a half with a pending follower `f` is not next to the row**: `g` reads the level `X` and takes the colour `a`, true or foreign; another follower `k` of the half is exactly on the row `R` of
`a` under `X`.  Then the leader is under `R` or more than `3/4` above it.  Any number of followers may be pending. -/
theorem lead_apart (O : SevenLooseBreak.Opn r α c e b b' l l' T) (st : s₀ ≤ t) (tT : t ≤ T) (still : ∀ i, Inner w.1.n (plc r α c s₀ i).1 → tgt r α c s₀ i = plc r α c s₀ i)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → SevenLooseInner.Indoors r α c b b' l l' v ∧ SevenLooseInner.LooseOrder r α c b b' l l' v)
    (first : ∀ v, s₀ ≤ v → v < t → ¬ SevenLooseInner.LastStep r α c v) (V : Views w.1.col (plc r α c t) g a X) (hf : f ∈ SevenSeenService.halfOf (plc r α c t) b')
    (old : tgt r α c t f ≠ plc r α c t f) (hk : k ∈ SevenSeenService.halfOf (plc r α c t) b') (kf : k ≠ f) (k0 : (plc r α c t k).2 = row X (rk (palette w.1.col) a)) :
    (plc r α c t l').2 < row X (rk (palette w.1.col) a) ∨ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t l').2 := by
  have D := O.duo
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).1.all D)
  have hi := inner_of tm (SevenSeenService.mem_half.1 hf).1
  have ne := height_ne D hi old
  obtain ⟨x, x1, x2, x3, x4⟩ := last_call D hi (renewed_of_still D still st f hi ne) ne
  exact SevenLastCrossLow.lead_not_flat O x2 tT (fun u h1 h2 => (JK u (x1.trans h1) h2).1) (fun u h1 h2 => (JK u (x1.trans h1) h2).2.loose.sink)
    (fun u h1 h2 => (JK u (x1.trans h1) h2).2.half') (first x x1 x2) x3.2.1 x4 V hf (lt_of_le_of_ne ((JK t st le_rfl).2.loose.sink f hi) ne) rfl hk kf k0

/-- **What is left at the first last step `t` after `s₀`**, a time with `LooseOrder` and no old target of a follower: (A) and (B) as in `SevenLastCrossOld.OldLeft`, or (C), that is C1 or C2 with the true
colour, and then also: every pending follower was called after `s₀`, and the leader of a half with a pending follower `f` and another one exactly on the row `R` of the colour that `g` reads is under `R` or
more than `3/4` above `R`. -/
def RootLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s₀ s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ SevenLooseInner.LastStep r α c t ∧ (∀ v, s₀ ≤ v → v < t → ¬ SevenLooseInner.LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
    ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ Home r α c t) ∨
      (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
      ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧
        (∀ v, s₀ ≤ v → v ≤ t → SevenLooseInner.Indoors r α c b b' l l' v ∧ SevenLooseInner.LooseOrder r α c b b' l l' v) ∧ ∃ g a X i j, SevenLooseCut.Called r α c t g ∧
        i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j ∧
        Views w.1.col (plc r α c t) g a X ∧ SevenLastTwoOld.RemainsMany r α c l l' g a X t ∧
        (∀ f, Inner w.1.n (plc r α c t f).1 → tgt r α c t f ≠ plc r α c t f → ∃ x, s₀ ≤ x ∧ x < t ∧ SevenLooseCut.Called r α c x f ∧ ∀ y, x < y → y < t → ¬ r.Looks y f) ∧
        (∀ β p f k, Leads (plc r α c t) β p → f ∈ SevenSeenService.halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f → k ∈ SevenSeenService.halfOf (plc r α c t) β → k ≠ f →
          (plc r α c t k).2 = row X (rk (palette w.1.col) a) →
          (plc r α c t p).2 < row X (rk (palette w.1.col) a) ∨ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2) ∧
        (((¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧
              ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧ j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k) ∧
            (∀ f f', ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) ∧
            ∃ β p ν d, Leads (plc r α c t) β p ∧ SevenLooseHalves.Nearest (plc r α c t) w.1.col β ν d ∧ KeptAt r α c β p ν d t ∧
              row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2 ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t p).2) ∨
          (a = w.1.col g ∧ ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
            ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)))))

/-- **From `OldRooted`: the start is over in time, or `RootLeft`**, even `n ≥ 8`.  The version of `SevenLastCrossOld.over_or_left_old` that says more about case C; no case is closed. -/
theorem over_or_left_root (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : SevenLooseBreak.Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastCrossOld.OldRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ s₀ ≤ s, SevenLooseInner.LooseOrder r α c b b' l l' s₀ ∧ (∀ i, Inner w.1.n (plc r α c s₀ i).1 → tgt r α c s₀ i = plc r α c s₀ i) ∧
      RootLeft r α c b b' l l' s₀ s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := SevenLastCrossOld.over_or_left_old D n8 hF hH hN hJ (s := s₀) (T := T) ⟨s₀, le_rfl, h2, still, fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  -- the number of epochs is large, and Lean must not compute it
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : SevenLooseBreak.Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨t, t1, tT, hL, first, S, LO, h⟩ := (left (epochs_earlier h1 hE)).resolve_left hO
  refine .inr ⟨s₀, h1, h2, still, t, not_lt.1 fun h5 => h4 t t1 h5 hL, tT, hL, first, S, ?_⟩
  rcases h with h | h | ⟨hb, g, a, X, i, j, hc, ij, hi, hj, oi, oj, V, Q, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  have JK := LO fun β p h => by rw [(hb β p h).2, SevenRowGroups.offs_base (SevenRowGroups.ne_zero D.n5 D.even h.1)]
  refine .inr (.inr ⟨hb, JK, g, a, X, i, j, hc, ij, hi, hj, oi, oj, V, Q, fun f hf old => ?_, fun β p f k hp hf old hk kf k0 => ?_, h⟩)
  · have ne := height_ne D hf old
    exact last_call D hf (renewed_of_still D still t1 f hf ne) ne
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lead_apart ⟨D.symm, hF, O.3⟩ t1 tT still (fun v h5 h6 => ⟨(JK v h5 h6).1.symm, (JK v h5 h6).2.symm⟩) first V hf old hk kf k0
    · exact lead_apart O t1 tT still JK first V hf old hk kf k0

end level

end SevenLastManyTrue

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
