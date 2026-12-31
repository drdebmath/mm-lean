module

public import MobilityMatters.Survey.Separation.Async.SevenLevels

@[expose] public section

/-!
# Seventh revision for `separation/async`: one low follower caps the common `Ξ`, and what is left below the next level (even `n`)

Hub task 7229.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189 (signals and last signals: p. 188).  **The program is our own seventh revision**
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey
row is booked.

**`SevenDrift.LowWide` is NOT decided here, neither proved nor refuted.**  Of the four steps of the task, step (1) is proved in the
form below, step (2) in a weaker form, with exceptions; steps (3) and (4) are open.

`κ` is the number of colours; heights are in grid units; `row Ξ k = Ξ - k - 1/2`.  A follower *fits* `Ξ` if it is on its row under
`Ξ`, or on `Ξ`, or being called (`Called`), or, in a last phase, within `1/4` of its row.

| source | Lean | status |
|---|---|---|
| the followers' half of `Span`, with free constants | `SevenDrift.LowWide C₁ C₂` | STATED ONLY (there), OPEN for large constants; not used here |
| p. 188, one *Look*: a new target of a follower has one level `Ξ`, and **all** other followers of both halves fit it | `SevenSecondRound.level_look`; on runs `level_run` | PROVED; premises: the cells (`FCol`), `n ≥ 5` even, the break not complete |
| when a follower is raised, all leaders are on their base columns (that only a last phase raises: with `level_run`) | `SevenSecondRound.raised_last` | PROVED; premises: `Framed`, `n ≥ 5` even, two colours, the break not complete |
| a follower not above its row under `Ξ₀` keeps the level at most `Ξ₀`, in a last phase at most `Ξ₀ + 1/4` | `SevenSecondRound.level_le` | PROVED (one *Look*) |
| **step (1), runs**: if place and target of a follower `f` are not above its row under `Ξ₀` at time `s`, then until `f` is raised every new target of another follower has a level at most `Ξ₀`, in a last phase at most `Ξ₀ + 1/4` | `SevenSecondRound.no_rise`, by `capped_run` | PROVED; premises: `Framed` at time 0, `n ≥ 5` even, two colours, the break not complete at that *Look* |
| a follower exactly on its row pins the level: `Ξ₀`; or its own height, with all leaders at most `1/3` below it; or it is being called; in a last phase at most `1/4` from `Ξ₀` | `SevenSecondRound.level_pinned` | PROVED (one *Look*) |
| while `f` rests on its row, is not being called, and not all leaders are at most `1/3` below it, a new target is at most `1/2` below the last row under `Ξ₀`, and not below it if a leader is off its base column | `SevenSecondRound.floor_look` | PROVED (one *Look* of a run); premises: `Framed`, `n ≥ 5` even, two colours, the break not complete |
| step (2), weaker, runs: while `f` rests on its row and is low for a leader, each other follower keeps its target of the time `s` or has one at most `1/2` below the last row under `Ξ₀`; or `f` has been called; or an event `SevenLevels.Exit` has occurred | `SevenSecondRound.no_deep` | PROVED; premises: the start is a frame, `n ≥ 5`, two colours, `b ≠ 0`, no clean state and no complete break before `t`, and at time `s`: the leader not outside, `Low`, `f` at rest on its row; `f` takes no new target up to `t` |
| step (2) as the task words it, for a team on one level `X`: no target given since `s` is more than `1/2` below `X`, with the same two exceptions | `SevenSecondRound.level_again` | PROVED, the premises of `no_deep`, and `f` has the last rank `κ` |
| step (2) without exceptions, and for the targets given before `s` | | NOT PROVED |
| step (3), no unsound view for a leader inside its base on such a level | | NOT PROVED |
| step (4), a bound on the number of rounds | | NOT PROVED |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

No open statement is a hypothesis.  `no_deep` uses `SevenLevels.low_or` and `SevenLevels.not_out_before`.

## How step (1) differs from its wording

* The task says "after the first follower is low".  A low follower that was stopped above its row does not keep `Ξ` down to the
  level of its signal.  The right level is `Ξ₀ = max (place, target) + rank + 1/2` of any follower: `no_rise` holds with it at every time.
* **The premise on old targets is not needed**: old targets of the other followers may be as deep as one likes.  In the rise of
  task 7206 both near followers were stopped above their rows, so no follower was on its row under the old `Ξ`.
* `f` itself is excepted: it may obey a signal of a higher level, but that never raises it.  A last phase can raise `f`; then
  `Ξ₀` has to be taken anew.  (The total rise is bounded in `Async/SevenRiseBase.lean`, which is not imported.)
* The statement is about the new targets of followers.  The levels of the views of leaders are not treated.

## What is left of step (2)

`no_deep` has two ways out.  (i) `f` is being called: its leader stands on its signal point under some `Ξ` strictly between the
height of `f` and `Ξ₀`.  (ii) `Exit`: a leader on its base column looks in a last phase, or the other leader signals to `f`, or `f` is
raised.  A second round has to pass through one of these, or through a new target of `f`, or it lives on targets that are older than `s`.

## Search: evidence, not a proof

The program of task 7219 (literal rules, long double, tolerance `10⁻¹¹`, **not exact arithmetic**), changed so that at every new
target of a follower it tests `level_look` and `level_pinned` for every other follower.  `n = 6`, two colours, all 14 colourings of
the followers, leaders of ranks (1,1), (1,2), (2,1); 98 runs, about 8 CPU-minutes.

* `8.2·10⁷` tests, no violation; the case "level equal to the height of the other follower" came `7.2·10⁵` times, "being called" 14 times.
* **Control, task 7160**: from the start of `SevenPhi.bad_run` the transient homecoming is found for all 14 colourings, and these
  14 runs ended by themselves.  The other 84 were cut by time.
* The highest final place of a follower was at most `3.75` below the start with old targets `1` below it, that is `κ + 3/4` below the
  planted depth (task 7219 saw `κ + 1/2` with leaders of rank 2).  No second round was seen.  This is weak evidence.

## What is left (a flat list)

1. The two ways out of `no_deep`: what can follow a call of `f` and an `Exit`.
2. The targets that are older than `s`.
3. Several followers in turn: `f` takes a new target, and another follower has to take its part in `no_deep`.
4. Steps (3) and (4), hence `LowWide` for even `n`.
5. The margin `√3/6 - 1/4` of item (3) of `SevenDrift`: not examined further.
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

namespace SevenSecondRound

open SevenSpan (Look plc tgt)
open SevenLowWide (Low)

/-! ## The level of a *Look* -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {z : ℝ × ℝ} {b Ξ Ξ₀ : ℝ}

/-- **The follower `g` is being called** under `Ξ`: it is strictly between its row and `Ξ`, and the leader of its half stands
exactly on the signal point for its column and its own rank. -/
def Called (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) (g : Fin n) : Prop :=
  row Ξ (rk (palette col) (col g)) < (x g).2 ∧ (x g).2 < Ξ ∧ ∃ b l, Leads x b l ∧ Own b (x g).1 ∧
    x l = sig n (palette col).card b Ξ (x g).1 (rk (palette col) (col g))

/-- All leaders are at most `1/3` below `Ξ` and not above it. -/
def Beneath (x : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop := ∀ b l, Leads x b l → Ξ - 1 / 3 ≤ (x l).2 ∧ (x l).2 ≤ Ξ

/-- **The new target `z` of the follower `i` comes from a signal under `Ξ`**: it is not above the place and not below the row of
some rank; some leader is off its base column; every other follower is on its row under `Ξ`, or on `Ξ` with all leaders at
most `1/3` below, or is being called. -/
def Signal (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (x i).2 ≤ Ξ ∧ z.2 ≤ (x i).2 ∧ (∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ row Ξ k ≤ z.2) ∧ (∃ b l, Leads x b l ∧ (x l).1 ≠ b) ∧
    ∀ g, g ≠ i → Inner n (x g).1 →
      (x g).2 = row Ξ (rk (palette col) (col g)) ∨ ((x g).2 = Ξ ∧ Beneath x Ξ) ∨ Called col x Ξ g

/-- **The new target `z` of the follower `i` comes from a last phase under `Ξ`**: all leaders are on their base columns, and
every other follower is at most `1/4` from its row under `Ξ`. -/
def Last (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (∀ b l, Leads x b l → (x l).1 = b) ∧ row Ξ (palette col).card - 1 / 4 ≤ z.2 ∧
    ∀ g, g ≠ i → Inner n (x g).1 → |(x g).2 - row Ξ (rk (palette col) (col g))| ≤ 1 / 4

theorem row_shift (Ξ v : ℝ) (k : ℕ) : row (Ξ + v) k = row Ξ k + v := by unfold row; ring

theorem sig_shift (n κ : ℕ) (b Ξ v u : ℝ) (k : ℕ) : sig n κ b (Ξ + v) u k = ((sig n κ b Ξ u k).1, (sig n κ b Ξ u k).2 + v) := by
  unfold sig; exact Prod.ext rfl (by simp only; ring)

/-- A lower rank has a higher row. -/
theorem row_anti {k k' : ℕ} (h : k ≤ k') (Ξ : ℝ) : row Ξ k' ≤ row Ξ k := by
  have : (k : ℝ) ≤ k' := by exact_mod_cast h
  unfold row; linarith

/-- **Every follower has another one in each half**, even `n`: in the half of `b` there is a follower that is not `i`. -/
theorem mate (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : ∀ j, FCol n (e j) (x j).1) (hb : Base n b) (i : Fin n) :
    ∃ g, g ≠ i ∧ Inner n (x g).1 ∧ Own b (x g).1 := by
  have hn6 : 6 ≤ n := by
    rcases Nat.lt_or_ge n 6 with h | h
    · exact absurd (show Odd n from ⟨2, by omega⟩) ho
    · exact h
  have hr : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have mk : ∀ a : ℕ, (ha : a < n) → 1 ≤ a → a + 2 ≤ n → 0 ≤ ((a : ℝ) - half n) * b →
      Inner n (x (e.symm ⟨a, ha⟩)).1 ∧ Own b (x (e.symm ⟨a, ha⟩)).1 := fun a ha h1 h2 h3 => by
    have hc' := hc (e.symm ⟨a, ha⟩)
    rw [Equiv.apply_symm_apply] at hc'
    have r1 : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have r2 : (a : ℝ) + 2 ≤ n := by exact_mod_cast h2
    have nb : ¬ Base n ((a : ℝ) - half n) := by
      rw [base_even ho, not_or]; constructor <;> intro h <;> linarith
    refine ⟨inner_of_fcol hn nb hc', ?_⟩
    rcases hc' with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h nb
    · unfold Own; rw [h]; exact h3
  have two : ∀ a a' : ℕ, (ha : a < n) → (ha' : a' < n) → a ≠ a' → e.symm ⟨a, ha⟩ ≠ i ∨ e.symm ⟨a', ha'⟩ ≠ i :=
    fun a a' ha ha' hne => by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hne (congrArg Fin.val (e.symm.injective (h.1.trans h.2.symm)))
  rcases (base_even ho).1 hb with rfl | rfl
  · have c1 : ((n - 2 : ℕ) : ℝ) = n - 2 := by push_cast [Nat.cast_sub (show 2 ≤ n by omega)]; ring
    have c2 : ((n - 3 : ℕ) : ℝ) = n - 3 := by push_cast [Nat.cast_sub (show 3 ≤ n by omega)]; ring
    have p1 := mk (n - 2) (by omega) (by omega) (by omega) (by rw [c1]; exact mul_nonneg (by linarith) (by linarith))
    have p2 := mk (n - 3) (by omega) (by omega) (by omega) (by rw [c2]; exact mul_nonneg (by linarith) (by linarith))
    exact (two (n - 2) (n - 3) (by omega) (by omega) (by omega)).elim (fun h => ⟨_, h, p1⟩) fun h => ⟨_, h, p2⟩
  · have p1 := mk 1 (by omega) le_rfl (by omega)
      (by push_cast; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    have p2 := mk 2 (by omega) (by omega) (by omega)
      (by push_cast; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    exact (two 1 2 (by omega) (by omega) (by omega)).elim (fun h => ⟨_, h, p1⟩) fun h => ⟨_, h, p2⟩

/-- **One *Look* of a follower has one level `Ξ` for the whole team**, even `n`, while the break is not complete.  A new target
comes from a signal or from a last phase, and all other followers of both halves fit the same `Ξ`. -/
theorem level_look (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : ∀ j, FCol n (e j) (x j).1) (hi : Inner n (x i).1) (hL : Look col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hz : z ≠ x i) : ∃ Ξ, Signal col x i z Ξ ∨ Last col x i z Ξ := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [h]; exact SevenSpan.way_self (x i) β)
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ht stay
  · exact absurd hi hu
  · exfalso
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff hA).1 hW'
    refine hW ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c, hcK, f, hfK, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  -- the painted view: every robot but `i`, and `i` with the colour `c`
  obtain ⟨S, hSd⟩ : ∃ S, S = Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) := ⟨_, rfl⟩
  rw [← hSd] at hS
  have hin : ∀ j, j ≠ i → (lower (x i).2 x j, if Inner n (x j).1 then col j else f (lower (x i).2 x j)) ∈ S := fun j hj => by
    rw [hSd]
    exact Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem (hQ.mem hj))
  have hof : ∀ q ∈ S, (∃ j, j ≠ i ∧ q = (lower (x i).2 x j, if Inner n (x j).1 then col j else f (lower (x i).2 x j))) ∨
      q = (((x i).1, 0), c) := fun q hq => by
    rw [hSd] at hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 hq0 with rfl | hq0
    · right; simp only; rw [ite_eq_left hi]
    · obtain ⟨j, hj, rfl⟩ := (hQ q0).1 hq0
      exact .inl ⟨j, hj, rfl⟩
  have hfin : ∀ g, g ≠ i → Inner n (x g).1 → (lower (x i).2 x g, col g) ∈ S := fun g hg hgi => by
    have := hin g hg; rwa [ite_eq_left hgi] at this
  have hli : ∀ {b l}, Leads x b l → l ≠ i := fun hl h => hi _ hl.1 (h ▸ hl.2)
  have near : ∀ q ∈ Q, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b := fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact (hS.1 b hb _ (hin j hj) hw).1
  have hT : tidy n Q = Q := tidy_eq near
  have colr : ∀ {j}, Inner n (x j).1 → OnCol n (x j).1 := fun {j} hj => by
    rcases hc j with ⟨hb', hw'⟩ | ⟨-, e'⟩
    · exact absurd hw' (hj _ hb')
    · exact ⟨e j, (e j).isLt, e'⟩
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l, hl, hnear, Ξ, k, ⟨hsig, k1, k2, hO, hfo, hgood⟩, hr, h0, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨hno, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- a signal
    obtain ⟨j, hj, rfl⟩ := (hQ l).1 hl
    have hw : Wide (x j).1 b := wide_of_near hnear
    have hlj : Leads x b j := ⟨hb, hw⟩
    have hOnS : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hqf => by
      rcases hof q hq with ⟨j', hj', rfl⟩ | rfl
      · rcases hc j' with ⟨h1, h2⟩ | ⟨-, h2⟩
        · exact absurd (hS.1 _ h1 _ hq h2).1 (hqf _ h1)
        · exact ⟨e j', (e j').isLt, h2⟩
      · exact colr hi
    have hKS : ∀ q ∈ S, q.2 ∈ palette col := fun q hq => by
      rcases hof q hq with ⟨j', -, rfl⟩ | rfl
      · simp only
        split_ifs
        · exact mem_palette col j'
        · exact hfK _
      · exact hcK
    obtain ⟨g₀, g1, g2, g3⟩ := mate hn ho hc hb i
    have hne : (x g₀).1 ≠ (x i).1 := fun h => g1 (by
      obtain ⟨a1, -⟩ := (hc g₀).resolve_left fun h' => g2 _ h'.1 h'.2
      have e1 := ((hc g₀).resolve_left fun h' => g2 _ h'.1 h'.2).2
      have e2 := ((hc i).resolve_left fun h' => hi _ h'.1 h'.2).2
      have : ((e g₀ : ℕ) : ℝ) = (e i : ℕ) := by linarith
      exact e.injective (Fin.ext (by exact_mod_cast this)))
    have hone : ∀ b', Base n b' → Own b' (x g₀).1 → b' = b := fun b' hb' ho' => by
      by_contra hbb
      obtain ⟨d1, d2, d3⟩ := SevenLateLooks.slot_mem (e := e) hn ho ⟨g₀, SevenLateLooks.inner_fo hc g2⟩
      have eg := ((hc g₀).resolve_left fun h' => g2 _ h'.1 h'.2).2
      have eg' : (x g₀).1 = SevenLateLooks.slot e g₀ := eg
      unfold Own at ho' g3
      rw [eg'] at ho' g3
      have hh : 0 < half n := by
        have : (5 : ℝ) ≤ n := by exact_mod_cast hn
        unfold half; linarith
      have bb : b' = -b := by
        rcases (base_even ho).1 hb with h1 | h1 <;> rcases (base_even ho).1 hb' with h2 | h2 <;>
          first | exact absurd (h2.trans h1.symm) hbb | linarith
      have z0 : SevenLateLooks.slot e g₀ * b = 0 := by rw [bb] at ho'; linarith
      rcases mul_eq_zero.1 z0 with h | h
      · exact d3 h
      · rcases (base_even ho).1 hb with h1 | h1 <;> linarith
    have hlone : ∀ l' ∈ S, Wide l'.1.1 b →
        l' = (lower (x i).2 x j, if Inner n (x j).1 then col j else f (lower (x i).2 x j)) := fun l' hl' hw' => by
      rcases hof l' hl' with ⟨j', -, rfl⟩ | rfl
      · rw [SevenSpan.lead_one hn hc ⟨hb, hw'⟩ hlj]
      · exact absurd hw' (hi b hb)
    have G := (SevenLowWide.gate_same hb hOnS hKS (colr hi) hO hfo k1 k2 hone (hin j hj) hw hlone hsig (hfin g₀ g1 g2) g2.foll
      hne (hgood _ (hQ.mem g1) g2.foll g3 fun h => hne (show (lower (x i).2 x g₀).1 = (((x i).1, (0 : ℝ)) : ℝ × ℝ).1 from congrArg Prod.fst h)) hS).1
    have off1 := (SevenLowWide.sig_circle (Ξ := Ξ) hb (colr hi) hO hfo k1 k2).2.1
    refine ⟨Ξ + (x i).2, .inl ⟨by linarith, ?_, ⟨k, k1, k2, ?_⟩, ⟨b, j, hlj, ?_⟩, fun g hg hgi => ?_⟩⟩
    · rw [ez, ht]; simp only; nlinarith
    · rw [ez, ht, row_shift]; simp only; nlinarith
    · rw [← hsig] at off1; exact off1
    have hgS := hfin g hg hgi
    have right : Right (palette col) Ξ (lower (x i).2 x g, col g) →
        (x g).2 = row (Ξ + (x i).2) (rk (palette col) (col g)) := fun h => by
      have h : (x g).2 - (x i).2 = row Ξ (rk (palette col) (col g)) := h
      rw [row_shift]; linarith
    rcases G with hI | hall
    swap
    · exact .inl (right (hall _ hgS hgi.foll))
    rcases hI.2.1 _ hgS hgi.foll with (h | h) | ⟨b', hb', ho', ⟨r1, r2⟩, l', hl', hw', el⟩
    · -- on the level
      have h : (x g).2 - (x i).2 = Ξ := h
      refine .inr (.inl ⟨by linarith, fun b₁ l₁ hl₁ => ?_⟩)
      rcases hI.2.2 b₁ hl₁.1 _ (hin l₁ (hli hl₁)) hl₁.2 with h' | ⟨q, hq, hqf, hqo, ⟨τ, τ0, τ1, -, a2⟩, -⟩
      · have : (x l₁).2 - (x i).2 = Ξ := congrArg Prod.snd h'
        constructor <;> linarith
      · have c1 := (SevenLowWide.sig_circle (Ξ := Ξ) hl₁.1 (hOnS q hq hqf) hqo hqf (rk_pos (hKS q hq)) (rk_le _ q.2)).2.2
        have c2 := SevenLowWide.sig_floor n (palette col).card (rk (palette col) q.2) b₁ Ξ q.1.1
        have a2 : (x l₁).2 - (x i).2 - Ξ = τ * ((sig n (palette col).card b₁ Ξ q.1.1 (rk (palette col) q.2)).2 - Ξ) := a2
        constructor <;> nlinarith
    · exact .inl (right h)
    · -- being called
      have r1 : row Ξ (rk (palette col) (col g)) < (x g).2 - (x i).2 := r1
      have r2 : (x g).2 - (x i).2 < Ξ := r2
      refine .inr (.inr ⟨by rw [row_shift]; linarith, by linarith, b', ?_⟩)
      rcases hof l' hl' with ⟨j', -, rfl⟩ | rfl
      · refine ⟨j', ⟨hb', hw'⟩, ho', ?_⟩
        have el : lower (x i).2 x j' = sig n (palette col).card b' Ξ (x g).1 (rk (palette col) (col g)) := el
        rw [sig_shift, ← el]
        exact Prod.ext rfl (by unfold lower; simp only; ring)
      · exact absurd hw' (hi b' hb')
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  -- a last phase
  have p1 := (abs_le.1 (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) hi.foll).1)
  change -(1 / 4) ≤ (0 : ℝ) - row Ξ (rk (palette col) c') ∧ (0 : ℝ) - row Ξ (rk (palette col) c') ≤ 1 / 4 at p1
  have ra := row_anti (rk_le (palette col) c') Ξ
  have fl : ∀ τ : ℝ, t = ((x i).1, τ) → row Ξ (rk (palette col) c') - 1 / 4 ≤ τ →
      row (Ξ + (x i).2) (palette col).card - 1 / 4 ≤ (partWay (x i) (t.1, t.2 + (x i).2) β).2 := fun τ h h1 => by
    rw [ez, h, row_shift]; simp only
    nlinarith [mul_nonneg b0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 b1) (by linarith [p1.1] :
      0 ≤ -(row Ξ (rk (palette col) c') - 1 / 4))]
  refine ⟨Ξ + (x i).2, .inr ⟨fun b l hl => ?_, ?_, fun g hg hgi => ?_⟩⟩
  · by_contra hne
    exact hno ⟨b, hl.1, _, hQ.mem (hli hl), hl.2, hne⟩
  · rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ht stay
    · exact fl _ ht le_rfl
    · exact fl _ ht (by linarith)
    · exact absurd ht stay
    · exact fl _ ht (by linarith)
  · have a := (hR.1.1.2.1 _ (Finset.mem_insert_of_mem (hQ.mem hg)) hgi.foll).1
    change |(x g).2 - (x i).2 - row Ξ (rk (palette col) (col g))| ≤ 1 / 4 at a
    rw [row_shift, show (x g).2 - (row Ξ (rk (palette col) (col g)) + (x i).2) =
      (x g).2 - (x i).2 - row Ξ (rk (palette col) (col g)) by ring]
    exact a

/-- **A follower that is not above its row under `Ξ₀` keeps every level at most `Ξ₀`**, in a last phase at most `Ξ₀ + 1/4`. -/
theorem level_le {f : Fin n} (hf : Inner n (x f).1) (hfi : f ≠ i) (h : (x f).2 ≤ row Ξ₀ (rk (palette col) (col f))) :
    (Signal col x i z Ξ → Ξ ≤ Ξ₀) ∧ (Last col x i z Ξ → Ξ ≤ Ξ₀ + 1 / 4) := by
  have r0 : (0 : ℝ) ≤ rk (palette col) (col f) := Nat.cast_nonneg _
  constructor
  · rintro ⟨-, -, -, -, a⟩
    unfold row at h
    rcases a f hfi hf with a | ⟨a, -⟩ | ⟨a, -⟩
    · unfold row at a; linarith
    · linarith
    · unfold row at a; linarith
  · rintro ⟨-, -, a⟩
    have := (abs_le.1 (a f hfi hf)).1
    unfold row at this h
    linarith

/-- **A follower exactly on its row under `Ξ₀` pins the level**: a signal has the level `Ξ₀`; or its level is the height of this
follower, and then all leaders are at most `1/3` below it; or this follower is being called.  In a last phase the level is at
most `1/4` from `Ξ₀`. -/
theorem level_pinned {f : Fin n} (hf : Inner n (x f).1) (hfi : f ≠ i) (h : (x f).2 = row Ξ₀ (rk (palette col) (col f))) :
    (Signal col x i z Ξ → Ξ = Ξ₀ ∨ (Ξ = (x f).2 ∧ Beneath x (x f).2) ∨ Called col x Ξ f) ∧
      (Last col x i z Ξ → |Ξ - Ξ₀| ≤ 1 / 4) := by
  constructor
  · rintro ⟨-, -, -, -, a⟩
    rcases a f hfi hf with a | ⟨a, a'⟩ | a
    · left; rw [h] at a; unfold row at a; linarith
    · exact .inr (.inl ⟨a.symm, a ▸ a'⟩)
    · exact .inr (.inr a)
  · rintro ⟨-, -, a⟩
    have := a f hfi hf
    rw [h] at this
    unfold row at this
    rw [show Ξ - Ξ₀ = -(Ξ₀ - ((rk (palette col) (col f) : ℝ) + 1 / 2) - (Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2))) by ring,
      abs_neg]
    exact this

end look

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- The robot `g` takes a new target at time `u`. -/
def New (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (u : ℕ) : Prop :=
  tgt r α c (u + 1) g ≠ tgt r α c u g

/-- The new target of `f` at time `u` is above its place. -/
def Raised (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (f : Fin w.1.n) (u : ℕ) : Prop :=
  New r α c f u ∧ (plc r α c u f).2 < (tgt r α c (u + 1) f).2

/-- Place and target of `f` are not above the row of its colour under `Ξ₀`. -/
def Capped (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ₀ : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t f).2 ≤ row Ξ₀ (rk (palette w.1.col) (w.1.col f)) ∧ (tgt r α c t f).2 ≤ row Ξ₀ (rk (palette w.1.col) (w.1.col f))

/-- A new target comes from a *Look* at the old one. -/
theorem New.look (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {u : ℕ}
    (hFr : Framed α c (r.posAt u) (aimAt r u)) {g : Fin w.1.n} (h : New r α c g u) :
    tgt r α c u g = plc r α c u g ∧ plc r α c (u + 1) = plc r α c u ∧ Look w.1.col (plc r α c u) g (tgt r α c (u + 1) g) := by
  rcases SevenSpan.run_units hr hn h2 hFr with ⟨-, hy⟩ | ⟨i, β, -, -, -, -, hy⟩ | ⟨i, hi, hx, hy, hK⟩
  · exact absurd (congrFun hy g) h
  · exact absurd (congrFun hy g) h
  · by_cases hg : g = i
    · subst hg; exact ⟨hi, hx, hK⟩
    · exact absurd (hy g hg) h

/-- **The level of a new target on a run**, even `n`, while the break is not complete. -/
theorem level_run (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {u : ℕ}
    (hFr : Framed α c (r.posAt u) (aimAt r u)) (hW : ¬ SevenSpan.Complete r α c u) {g : Fin w.1.n}
    (hg : Inner w.1.n (plc r α c u g).1) (h : New r α c g u) :
    ∃ Ξ, Signal w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ ∨ Last w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ := by
  obtain ⟨h1, -, hK⟩ := h.look hr hn h2 hFr
  obtain ⟨-, e, he⟩ := id hFr
  exact level_look hn ho (fun j => (he j).1) hg hK hW fun h' => h (h'.trans h1.symm)

/-- **Only a last phase raises a follower**: then all leaders are on their base columns. -/
theorem raised_last (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {u : ℕ} (hFr : Framed α c (r.posAt u) (aimAt r u)) (hW : ¬ SevenSpan.Complete r α c u) {f : Fin w.1.n}
    (hf : Inner w.1.n (plc r α c u f).1) (h : Raised r α c f u) :
    ∀ b l, Leads (plc r α c u) b l → (plc r α c u l).1 = b := by
  obtain ⟨Ξ, h1 | h1⟩ := level_run hr hn ho h2 hFr hW hf h.1
  · exact absurd h.2 (not_lt.2 h1.2.1)
  · exact h1.1

/-- **A capped follower stays capped** until it is raised, whatever the other robots do. -/
theorem capped_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {Ξ₀ : ℝ} {f : Fin w.1.n} {s : ℕ} (h : Capped r α c Ξ₀ f s) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → ¬ Raised r α c f u) → Capped r α c Ξ₀ f t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro hR
    obtain ⟨i1, i2⟩ := ih fun u h1 h2 => hR u h1 (by omega)
    unfold Capped
    rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
      ⟨hx, hy⟩ | ⟨i, β, b0, b1, hi, hj, hy⟩ | ⟨i, -, hx, hy, -⟩
    · rw [hx, hy]; exact ⟨i1, i2⟩
    · rw [hy]
      refine ⟨?_, i2⟩
      by_cases hfi : f = i
      · subst hfi
        rw [hi]
        exact Settle.mix_le b0 b1 i1 i2
      · rw [hj f hfi]; exact i1
    · rw [hx]
      refine ⟨i1, ?_⟩
      by_cases hN : New r α c f t
      · exact (not_lt.1 fun h' => hR t ht t.lt_succ_self ⟨hN, h'⟩).trans i1
      · rw [not_not.1 hN]; exact i2

/-- **The common `Ξ` does not rise** (item (1) of task 7229), even `n`.  From a time `s` at which place and target of a follower
`f` are not above its row under `Ξ₀`, and until `f` is raised: every new target of another follower comes from a signal whose
level is at most `Ξ₀`, or from a last phase whose level is at most `Ξ₀ + 1/4`.  Nothing is assumed about old targets. -/
theorem no_rise (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : Framed α c (r.posAt 0) (aimAt r 0)) {Ξ₀ : ℝ} {f g : Fin w.1.n} {s u : ℕ}
    (hf : Inner w.1.n (plc r α c s f).1) (h : Capped r α c Ξ₀ f s) (hsu : s ≤ u) (hR : ∀ v, s ≤ v → v < u → ¬ Raised r α c f v)
    (hW : ¬ SevenSpan.Complete r α c u) (hg : Inner w.1.n (plc r α c u g).1) (hgf : g ≠ f) (hN : New r α c g u) :
    ∃ Ξ, (Signal w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ ∧ Ξ ≤ Ξ₀) ∨
      (Last w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ ∧ Ξ ≤ Ξ₀ + 1 / 4) := by
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF
  have hf' := SevenSpan.inner_same hn (he s) (he u) hf
  have hc := (capped_run hδ hr hn h2 hF h u hsu hR).1
  obtain ⟨Ξ, h1 | h1⟩ := level_run hr hn ho h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF u u.zero_le) hW hg hN
  · exact ⟨Ξ, .inl ⟨h1, (level_le hf' hgf.symm hc).1 h1⟩⟩
  · exact ⟨Ξ, .inr ⟨h1, (level_le hf' hgf.symm hc).2 h1⟩⟩

/-- A follower at rest that takes no new target stays where it is. -/
theorem rest_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {f : Fin w.1.n} {s : ℕ} (h : tgt r α c s f = plc r α c s f) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → ¬ New r α c f u) → plc r α c t f = plc r α c s f ∧ tgt r α c t f = plc r α c s f := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, h⟩
  | succ t ht ih =>
    intro hN
    obtain ⟨i1, i2⟩ := ih fun u h1 h2 => hN u h1 (by omega)
    have i3 : tgt r α c (t + 1) f = plc r α c s f := (not_not.1 (hN t ht t.lt_succ_self)).trans i2
    refine ⟨?_, i3⟩
    rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
      ⟨hx, -⟩ | ⟨i, β, -, -, hi, hj, -⟩ | ⟨i, -, hx, -, -⟩
    · rw [hx]; exact i1
    · by_cases hfi : f = i
      · subst hfi
        rw [hi, i1, i2]
        unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)
      · rw [hj f hfi]; exact i1
    · rw [hx]; exact i1

/-- **One new target while a follower rests on its row**, even `n`.  If `f` is on its row under `Ξ₀`, is not being called, and not
all leaders are at most `1/3` below it, then a new target of another follower is not below the last row under `Ξ₀` if a leader
is off its base column, and at most `1/2` below it in any case. -/
theorem floor_look (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {u : ℕ} (hFr : Framed α c (r.posAt u) (aimAt r u)) (hW : ¬ SevenSpan.Complete r α c u) {Ξ₀ : ℝ} {f g : Fin w.1.n}
    (hf : Inner w.1.n (plc r α c u f).1) (h : (plc r α c u f).2 = row Ξ₀ (rk (palette w.1.col) (w.1.col f)))
    (hC : ∀ Ξ, ¬ Called w.1.col (plc r α c u) Ξ f) (hB : ¬ Beneath (plc r α c u) (plc r α c u f).2)
    (hg : Inner w.1.n (plc r α c u g).1) (hgf : g ≠ f) (hN : New r α c g u) :
    row Ξ₀ (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (u + 1) g).2 ∧
      ((∃ b l, Leads (plc r α c u) b l ∧ (plc r α c u l).1 ≠ b) → row Ξ₀ (palette w.1.col).card ≤ (tgt r α c (u + 1) g).2) := by
  obtain ⟨Ξ, h1 | h1⟩ := level_run hr hn ho h2 hFr hW hg hN
  · rcases (level_pinned hf hgf.symm h).1 h1 with rfl | ⟨-, h3⟩ | h3
    · obtain ⟨-, -, ⟨k, -, k2, h4⟩, -⟩ := h1
      have := (row_anti k2 Ξ).trans h4
      exact ⟨by linarith, fun _ => this⟩
    · exact absurd h3 hB
    · exact absurd h3 (hC Ξ)
  · have h3 := (abs_le.1 ((level_pinned hf hgf.symm h).2 h1)).1
    refine ⟨?_, fun ⟨b, l, hl, hne⟩ => absurd (h1.1 b l hl) hne⟩
    have := h1.2.1
    unfold row at this ⊢
    linarith

/-- If all new targets of `g` are at least `L`, its target is the old one or at least `L`. -/
theorem old_or {L : ℝ} {g : Fin w.1.n} {s : ℕ} : ∀ t ≥ s, (∀ u, s ≤ u → u < t → New r α c g u → L ≤ (tgt r α c (u + 1) g).2) →
    tgt r α c t g = tgt r α c s g ∨ L ≤ (tgt r α c t g).2 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => .inl rfl
  | succ t ht ih =>
    intro h
    by_cases hN : New r α c g t
    · exact .inr (h t ht t.lt_succ_self hN)
    · rw [not_not.1 hN]; exact ih fun u h1 h2 => h u h1 (by omega)

/-- **No deep target is left** (item (2) of task 7229), even `n`, in a run from a frame, before the first clean state and the
first complete break.  From `s` to `t` the follower `f` rests on its row under `Ξ₀`, and at `s` it is low for a leader `l` that is
not outside its base.  Then `f` has been called; or an event `SevenLevels.Exit` has occurred; or every other follower still has
the target of the time `s` or one that is at most `1/2` below the last row under `Ξ₀`. -/
theorem no_deep (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {b : ℝ} (h0 : b ≠ 0) {Ξ₀ : ℝ} {f l : Fin w.1.n} {s t : ℕ} (hst : s ≤ t)
    (hB : SevenLevels.Before r α c t) (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0)
    (hlow : Low (plc r α c s) (tgt r α c s) f l) (hf : Inner w.1.n (plc r α c s f).1) (hrest : tgt r α c s f = plc r α c s f)
    (hrow : (plc r α c s f).2 = row Ξ₀ (rk (palette w.1.col) (w.1.col f))) (hN : ∀ u, s ≤ u → u < t → ¬ New r α c f u) :
    (∃ u Ξ, s ≤ u ∧ u < t ∧ Called w.1.col (plc r α c u) Ξ f) ∨ (∃ u, s ≤ u ∧ u < t ∧ SevenLevels.Exit r α c b f l u) ∨
      ∀ g, Inner w.1.n (plc r α c s g).1 → tgt r α c t g = tgt r α c s g ∨
        row Ξ₀ (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t g).2 := by
  by_cases h1 : ∃ u Ξ, s ≤ u ∧ u < t ∧ Called w.1.col (plc r α c u) Ξ f
  · exact .inl h1
  by_cases h3 : ∃ u, s ≤ u ∧ u < t ∧ SevenLevels.Exit r α c b f l u
  · exact .inr (.inl h3)
  refine .inr (.inr fun g hg => old_or t hst fun u u1 u2 hnew => ?_)
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF0
  have ho : ¬ Odd w.1.n := fun ho => h0 ((base_odd ho).1 hl.1)
  have at_ : ∀ {j v}, Inner w.1.n (plc r α c s j).1 → Inner w.1.n (plc r α c v j).1 := fun h =>
    SevenSpan.inner_same hn (he s) (he _) h
  have hp := (rest_run hδ hr hn h2 hF0 hrest u u1 fun v v1 v2 => hN v v1 (by omega)).1
  have hgf : g ≠ f := fun h => hN u u1 u2 (h ▸ hnew)
  refine (floor_look hr hn ho h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF0 u u.zero_le) (hB u u2).2 (at_ hf) (by rw [hp]; exact hrow)
    (fun Ξ h => h1 ⟨u, Ξ, u1, u2, h⟩) (fun h => ?_) (at_ hg) hgf hnew).1
  rcases SevenLevels.low_or hδ hr hn h2 hF0 h0 hl hf hin hlow u u1 with ⟨⟨-, h4, -⟩, -⟩ | ⟨v, v1, v2, o1, o2, h4⟩ | ⟨v, v1, v2, h4⟩
  · have := (h b l (SevenSpan.lead_same hn (he s) (he u) hl)).2
    linarith
  · exact SevenLevels.not_out_before hδ hr hn h2 hF h0 v2 (fun v hv => hB v (by omega)) (at_ hg) hnew
      (SevenSpan.lead_same hn (he s) (he v) hl) (at_ hf) o1 o2 h4
  · exact h3 ⟨v, v1, by omega, h4⟩

/-- **When the team comes to one level again** (item (2) of task 7229): as `no_deep`, with a follower `f` of the last rank.  If at
time `t` the followers are all on one level `X`, then each of them still has the target of the time `s` or one that is at most
`1/2` below `X`, unless `f` has been called or an event `SevenLevels.Exit` has occurred. -/
theorem level_again (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {b : ℝ} (h0 : b ≠ 0) {Ξ₀ X : ℝ} {f l : Fin w.1.n} {s t : ℕ}
    (hst : s ≤ t) (hB : SevenLevels.Before r α c t) (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0)
    (hlow : Low (plc r α c s) (tgt r α c s) f l) (hf : Inner w.1.n (plc r α c s f).1) (hrest : tgt r α c s f = plc r α c s f)
    (hrow : (plc r α c s f).2 = row Ξ₀ (rk (palette w.1.col) (w.1.col f)))
    (hlast : rk (palette w.1.col) (w.1.col f) = (palette w.1.col).card) (hN : ∀ u, s ≤ u → u < t → ¬ New r α c f u)
    (hX : ∀ g, Inner w.1.n (plc r α c s g).1 → (plc r α c t g).2 = X) :
    (∃ u Ξ, s ≤ u ∧ u < t ∧ Called w.1.col (plc r α c u) Ξ f) ∨ (∃ u, s ≤ u ∧ u < t ∧ SevenLevels.Exit r α c b f l u) ∨
      ∀ g, Inner w.1.n (plc r α c s g).1 → tgt r α c t g = tgt r α c s g ∨ X - 1 / 2 ≤ (tgt r α c t g).2 := by
  refine (no_deep hδ hr hn h2 hF h0 hst hB hl hin hlow hf hrest hrow hN).imp_right (.imp_right fun h g hg => ?_)
  have e1 : X = row Ξ₀ (palette w.1.col).card := by
    rw [← hX f hf, (rest_run hδ hr hn h2 (SevenLevels.framed_run hr hn hF) hrest t hst hN).1, hrow, hlast]
  rw [e1]; exact h g hg

end runs

end SevenSecondRound

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
