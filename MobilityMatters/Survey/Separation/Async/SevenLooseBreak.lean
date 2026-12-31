module

public import MobilityMatters.Survey.Separation.Async.SevenLooseOver

@[expose] public section

/-!
# Loose even teams: what follows a break of a leader (our revised program, seventh revision)

Hub task 7439, after task 7434 (`SevenLooseOver`).  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals, p. 188), never about the printed program: nothing here says that the
paper is right or wrong.  No survey row is booked.

All theorems are for **every even team of at least six robots with at least two colours**, `n = 6` included; `Loose` is not used, and except in
`idle_over_or_cut` no robot has to rest.  `κ` is the number of colours, `δ / α` the least move in units of the frame.

## Results

* `Opn.break_leg` (item 1): the new target of a leader that breaks (`SevenLooseOver.Breaks`, defined by the view only) and is not exactly `2/5` outside is a break
  leg of one of three kinds.
  * `Finished`: it ends `1/2` outside; or it begins `2 κ + 2` below all followers; or it is a **dive** (straight down) to `2 κ + 2` below the lowest
    follower, off the base column.
  * `Plumb`: the same dive exactly on the base column.
  * `Cut`: the scheduler stops it before that end, after at least one least move, straight down or level and outwards.
* `Opn.leg_end` (item 1), the state at the end of a finished leg: at its next *Look*, in the next epoch, the leader stands at its target, and it is `1/2` outside
  (`Half`), or `κ + 1` below place **and target** of some follower (`Deep`).
* `Opn.drop`, `Opn.called_near`, `leg_height` (item 1), the heights of the followers' targets: a target is never more than `κ + 1/2` below the place; a
  follower that gets a new one is near the height of the leader then; and a sound view has a height within `1/3` of a leader that is inside.
* `over_after_break` (item 2), **a finished leg ends the start**: at most `N + 3` epochs after the break the start is over, or the leg was `Cut` or `Plumb`.
* `idle_over_or_cut`: from idle robots, both leaders inside and off their base columns: over after `N + 4` epochs, or the first break leg was `Cut`.
* `good_or_column` (item 2), **breaks do not go on without good views**: in any `K (N₁ + N + 5) + N + 4` epochs the start gets over, or the leader has a good view
  (`Snd`) at a *Look*, or it comes to its base column or outside.  So `K`, the number of least moves in `1/3`, bounds the breaks that lead outwards, and
  `N₁` the cut dives on each vertical line.
* `over_or_home`: with a leader outside, place and target, in `N + 2` epochs the start gets over, or there is a homecoming.

`N`, `N₁` and `K` depend only on `κ`, `δ / α` and `H`, a bound on how far a leader is above a follower **in the frame** (`Low`); `count_exists` gives them.

## Why

1. **A leader is never far above a follower** (`Opn.rel`): at most `H + 4 κ + 5`, places and targets, at all times of an open run.  A robot gets a target that is no break only in a
   sound view, and there all heights are within about `κ + 1` of each other (`band`).
2. **`Half` and `Deep` last** (`Opn.lost_next`).  In both no view is sound and no homecoming is seen.  So the followers get no new target, and the leader only goes
   down, or from `1/2` outside to `2/5` outside when it is `2 κ + 2` below all.  Both leaders then come to a complete break, which is `Over`
   (`Opn.still`, with the steps of `SevenCalledBack`).
3. **A dive leaves a follower behind** (`Opn.kept`).  On one vertical line off the base column a leader is on signal points of one follower only
   (`SevenMixed.sig_col`), and each half has two followers.  The other one is not called during the dive, so it is `κ + 1` above the end of it.
4. **The count** (`Opn.line_end`, `Opn.inside_end`).  By 3 a leader cannot stay on one line without a good view; to leave it, it goes at least `δ / α` outwards.

On the base column a leader gives no signals, but there followers can move by last signals, and 3 fails.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| Item 1: `Opn.break_leg` (`O : Opn` up to `T`, `t ≤ T`, `hb : Breaks`, `h25` the leader is not exactly `2/5` outside) | PROVED here, for our revised program |
| Item 1: `Opn.leg_end` (`O`, `hl`, `hH`, `hS` the leader looks in a view that is not good, `hf : Finished`, `E` the next epoch, which ends by `T`) | PROVED here |
| Item 1: `Opn.drop`, `Opn.called_near` (`O`, `t ≤ T`, `hg` a follower, `hl`, `hz` it gets a new target), `leg_height` (`D : Duo`, `h0` the leader is inside, `hV`, `hX` the sound view) | PROVED here |
| Item 2: `over_after_break` (`D : Duo`, `hF : IsFrame`, `hH : Low`, `hN` the size of `N`, `hb`, `h25`, `hE` the epochs) | PROVED here |
| Item 2: `idle_over_or_cut` (`D`, `hn : 6 ≤ n`, `hF`, `hH`, `hN`, `hI : Inside`, `hoff`, `hE`) | PROVED here |
| Item 2: `good_or_column` (`D`, `hF`, `hH`, `hN`, `hN₁`, `hK` the sizes, `hE`) | PROVED here |
| `over_or_home` (`D`, `hF`, `hH`, `hN`, `h` the leader is outside, `hE`) | PROVED here |
| The number of good views between which cut legs come again, so getting over from every idle start | OPEN |
| A dive exactly on the base column (`Plumb`); breaks of a leader exactly `2/5` outside | OPEN |
| A homecoming while the other leader still has a break as pending target | OPEN here |
| Item 3, the exception `Rows` of `SevenLooseOver`, and leaders that move on rays without a break | NOT PROVED here |
| Theorem 2 of the paper | NOT STATED here |

`Opn` is: `Duo` (an admitted run, even `n ≥ 5`, two colours, the two leaders), the start is a frame, and it is not over up to `T`.

**No search was run for this file**, although the task asks for one first: the statements were worked out by hand and are proved for all runs.  Nothing here is
evidence for or against an endless run with breaks that are cut short.  The hypotheses of `idle_over_or_cut` other than the sizes hold in the run of
`SevenLooseRun.two_heights`, by `SevenLooseOver.heights_need_break`, and in it a leader breaks.

## What still separates this from the row

* Cut legs between good views: a good view can lead the leader back up a ray, or inwards to a signal point, and then it can break again.  By `good_or_column` each
  round needs a good view, and by `over_after_break` each break in it is cut short.  Open is a bound on the number of rounds, or a run without end.
* The base column: `Plumb`, homecomings, and `Rows`.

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

namespace SevenLooseBreak

open Settle (Cells le_mix mix_le)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo Moved rule_foll rule_lead sig_col snd_low out_not_snd)
open SevenRowGroups (Shows)
open SevenCalledBack (Aim rule_break lead_offs)
open SevenPoor (gate_shows)
open SevenLooseOver (view_reach reach_disc)

/-! ## What a sound view says about the heights -/

section units

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b ρ v : ℝ} {i : Fin n} {S : GridView m} {K : Finset (Fin m)}
  {z : ℝ × ℝ}

/-- In sound places all followers are between `κ + 3/4` below and `1/4` above one height `X`, all leaders between `κ + 1/2` below and `1/3` above it. -/
theorem band (h : Sound n K S) (hall : ∀ j, ∃ c, (((x j).1, (x j).2 - v), c) ∈ S) : ∃ X,
    (∀ g, Inner n (x g).1 → X - K.card - 3 / 4 ≤ (x g).2 ∧ (x g).2 ≤ X + 1 / 4) ∧
    ∀ β l, Leads x β l → X - K.card - 1 / 2 ≤ (x l).2 ∧ (x l).2 ≤ X + 1 / 3 := by
  have hr : ∀ c, (rk K c : ℝ) ≤ K.card := fun c => by exact_mod_cast rk_le K c
  have h0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  have hr0 : ∀ c, (0 : ℝ) ≤ rk K c := fun c => Nat.cast_nonneg _
  have hs : ∀ β Ξ l, Reach n K S β Ξ l → Ξ - 1 / 3 ≤ l.2 ∧ l.2 ≤ Ξ + 1 / 3 := by
    rintro β Ξ l (e | ⟨q', -, -, -, ⟨s, s0, s1, -, e⟩, -⟩)
    · rw [e]; constructor <;> simp only <;> linarith
    · have e' : (sigOf n K β Ξ q').2 - Ξ = -(Real.sin (ang n K.card β q'.1.1 (rk K q'.2)) / 3) := by
        unfold sigOf sig; ring
      rw [e'] at e
      have h1 := mul_le_mul_of_nonneg_left (Real.sin_le_one (ang n K.card β q'.1.1 (rk K q'.2))) s0
      have h2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (ang n K.card β q'.1.1 (rk K q'.2))) s0
      constructor <;> linarith
  obtain ⟨-, Ξ, ⟨-, hg, hlead⟩ | ⟨hg, hlead⟩⟩ := h
  · refine ⟨Ξ + v, fun g hgi => ?_, fun β l hl => ?_⟩
    · obtain ⟨c, hc⟩ := hall g
      have h2 : Ξ - K.card - 1 / 2 ≤ (x g).2 - v ∧ (x g).2 - v ≤ Ξ := by
        rcases hg _ hc hgi.foll with (e | e) | ⟨_, -, -, ⟨h1, h2⟩, -⟩
        · have e : (x g).2 - v = Ξ := e
          constructor <;> linarith
        · have e : (x g).2 - v = row Ξ (rk K c) := e
          unfold row at e
          constructor <;> linarith [hr c, hr0 c]
        · have h1 : row Ξ (rk K c) < (x g).2 - v := h1
          have h2 : (x g).2 - v < Ξ := h2
          unfold row at h1
          constructor <;> linarith [hr c]
      constructor <;> linarith [h2.1, h2.2]
    · obtain ⟨c, hc⟩ := hall l
      have h2 := hs β Ξ _ (hlead β hl.1 _ hc hl.2)
      simp only at h2
      constructor <;> linarith [h2.1, h2.2]
  · refine ⟨Ξ + v, fun g hgi => ?_, fun β l hl => ?_⟩
    · obtain ⟨c, hc⟩ := hall g
      have h2 := abs_le.1 (hg _ hc hgi.foll).1
      unfold off row at h2
      simp only at h2
      constructor <;> linarith [h2.1, h2.2, hr c, hr0 c]
    · obtain ⟨c, hc⟩ := hall l
      have h2 : Ξ - K.card - 1 / 2 ≤ (x l).2 - v ∧ (x l).2 - v ≤ Ξ + 1 / 3 := by
        rcases hlead β hl.1 _ hc hl.2 with ⟨-, -, e⟩ | e | ⟨-, h, h', -⟩ | ⟨-, h | ⟨-, -, h, h'⟩⟩
        · have e : (x l).2 - v = row Ξ (rk K c) := e
          unfold row at e
          constructor <;> linarith [hr c, hr0 c]
        · have e : (x l).2 - v = Ξ := congrArg Prod.snd e
          constructor <;> linarith
        · unfold row at h
          simp only at h h'
          constructor <;> linarith [hr c]
        · have := hs β Ξ _ h
          simp only at this
          constructor <;> linarith [this.1, this.2]
        · unfold row at h
          simp only at h h'
          constructor <;> linarith
      constructor <;> linarith [h2.1, h2.2]

theorem snd_band (h : Snd col x i) : ∃ X,
    (∀ g, Inner n (x g).1 → X - (palette col).card - 3 / 4 ≤ (x g).2 ∧ (x g).2 ≤ X + 1 / 4) ∧
    ∀ β l, Leads x β l → X - (palette col).card - 1 / 2 ≤ (x l).2 ∧ (x l).2 ≤ X + 1 / 3 := by
  obtain ⟨a, -, h⟩ := h
  refine band (v := 0) h fun j => ⟨if j = i then a else col j, ?_⟩
  rw [sub_zero]
  exact Finset.mem_image_of_mem (fun j => (x j, if j = i then a else col j)) (Finset.mem_univ j)

/-- A follower that gets a new target while no break is complete has a sound view. -/
theorem foll_band (hi : Inner n (x i).1) (hT : Turn col x i ρ z) (hW : ¬ ∃ h, WaitX x h) (hz : z ≠ x i) : ∃ X,
    (∀ g, Inner n (x g).1 → X - (palette col).card - 3 / 4 ≤ (x g).2 ∧ (x g).2 ≤ X + 1 / 4) ∧
    ∀ β l, Leads x β l → X - (palette col).card - 1 / 2 ≤ (x l).2 ∧ (x l).2 ≤ X + 1 / 3 := by
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, rfl, -⟩ := hT
  by_cases hG : Gate n (palette col) Q (x i).1
  · obtain ⟨S, hV, hS, -⟩ := gate_shows hQ hG
    exact band hS fun j => (hV.all j).imp fun _ h => h.1
  · exfalso
    rcases SevenCalls.closed_rule hG hQ hs hi with rfl | ⟨h, hW', -⟩
    · exact hz (SevenSpan.way_self (x i) β)
    · exact hW ⟨h, hW'⟩

/-- A leader with a sound view: its new target is at most `2 κ + 2` above each follower, and above its own place. -/
theorem lead_up (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hT : Turn col x i ρ z) (hS : Snd col x i) :
    (∀ g, Inner n (x g).1 → z.2 ≤ (x g).2 + 2 * (palette col).card + 2) ∧ z.2 ≤ (x i).2 + 2 * (palette col).card + 2 := by
  obtain ⟨X, h1, h2⟩ := snd_band hS
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have h0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have h3 := (SevenSpan.look_leader hn hc ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩ hl (lo := X - (palette col).card - 3 / 4) (hi := X + 1 / 3)
    (fun f hf => ⟨(h1 f hf).1, by linarith [(h1 f hf).2]⟩)
    (fun β l hl => ⟨by linarith [(h2 β l hl).1], by linarith [(h2 β l hl).2]⟩)).2
  exact ⟨fun g hg => by linarith [(h1 g hg).1], by linarith [(h2 b i hl).1]⟩

end units

/-! ## Three invariants of an open run from a frame -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f : Fin w.1.n}
  {s t u v T N : ℕ} {B H : ℝ}

/-- The setting: an admitted run from a frame, even `n`, the two leaders, and the start is not over up to `T`. -/
structure Opn (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  frame : IsFrame w.1.n α c (Finset.univ.image w.1.start)
  opn : ∀ t ≤ T, ¬ Over r α c t

theorem Opn.symm (O : Opn r α c e b b' l l' T) : Opn r α c e b' b l' l T := ⟨O.duo.symm, O.frame, O.opn⟩

theorem Opn.no_wait (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : ¬ ∃ h, WaitX (plc r α c t) h :=
  SevenRowGroups.no_wait O.duo.pos O.duo.adm O.duo.n5 O.duo.two O.frame O.opn ht

theorem Opn.idle (O : Opn r α c e b b' l l' T) : tgt r α c 0 = plc r α c 0 := by
  unfold tgt plc; rw [(SevenFirstTargets.start_framed O.duo.adm O.duo.n5 O.frame).2]

theorem Opn.no_leader (O : Opn r α c e b b' l l' T) (hg : Inner w.1.n (plc r α c t g).1) : g ≠ l' := fun h => hg _ (O.duo.lead' t).1 (h ▸ (O.duo.lead' t).2)

/-- One event, for the height of a follower. -/
theorem Opn.foll_ev (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Inner w.1.n (plc r α c t g).1) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) ∧
      tgt r α c (t + 1) g = tgt r α c t g) ∨
    ((plc r α c (t + 1) g).2 = (plc r α c t g).2 ∧ (tgt r α c (t + 1) g = plc r α c t g ∨
      ((plc r α c t g).2 - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (t + 1) g).2 ∧
        ∀ β q, Leads (plc r α c t) β q → (plc r α c t q).2 ≤ (plc r α c t g).2 + (palette w.1.col).card + 2))) := by
  rcases O.duo.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · exact .inl ⟨β, b0, b1, by rw [e1]; rfl, e2⟩
  · refine .inr ⟨by rw [e2], ?_⟩
    by_cases hz : tgt r α c (t + 1) g = plc r α c t g
    · exact .inl hz
    refine .inr ⟨?_, fun β q hq => ?_⟩
    · rcases rule_foll O.duo.n5 (O.duo.cells t) hg hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
      · exact absurd h hz
      · exact absurd ⟨h, h'⟩ (O.no_wait ht)
      · exact absurd h hz
      · exact h.2.1
    · obtain ⟨X, h1, h2⟩ := foll_band hg hT (O.no_wait ht) hz
      linarith [(h1 g hg).1, (h2 β q hq).2]

/-- One event, for the height of a leader. -/
theorem Opn.lead_ev (O : Opn r α c e b b' l l' T) (ht : t ≤ T) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) ∧
      tgt r α c (t + 1) l' = tgt r α c t l') ∨
    ((plc r α c (t + 1) l').2 = (plc r α c t l').2 ∧ ((tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 ∨
      ((∀ g, Inner w.1.n (plc r α c t g).1 → (tgt r α c (t + 1) l').2 ≤ (plc r α c t g).2 + 2 * (palette w.1.col).card + 2) ∧
        (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 + 2 * (palette w.1.col).card + 2))) := by
  rcases O.duo.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
  · exact .inl ⟨β, b0, b1, by rw [e1]; rfl, e2⟩
  · refine .inr ⟨by rw [e2], ?_⟩
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · exact .inr (lead_up O.duo.n5 (O.duo.cells t) (O.duo.lead' t) hT hS)
    refine .inl ?_
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · rcases rule_lead O.duo.n5 (O.duo.cells t) (O.duo.lead' t) O.duo.b0' hT with ⟨H, hH, β, b0, b1, hz⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
      · obtain ⟨⟨k1, -⟩, k2⟩ := hH.2.1 b' l' (O.duo.lead' t)
        rw [hz]
        exact mix_le b0 b1 le_rfl (by show H ≤ _; linarith)
      · exact absurd h (O.no_wait ht)
      · exact absurd h hS
      · obtain ⟨w', -, -, t', β, b0, b1, hz, -, hG⟩ := h
        rw [hz]; exact (SevenMixed.goes_mono O.duo.b0' hG b0 b1).2
    · exact (O.duo.bad_mono hl ⟨hH, hS⟩).2

/-- **A target of a follower is at most `κ + 1/2` below its place**, at every time of an open run. -/
theorem Opn.drop (O : Opn r α c e b b' l l' T) : ∀ t ≤ T, ∀ g, Inner w.1.n (plc r α c t g).1 →
    (plc r α c t g).2 - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t g).2 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro t
  induction t with
  | zero => intro _ g _; rw [O.idle]; linarith
  | succ t ih =>
    intro ht g hg
    have hg' := O.duo.inner t hg
    have h := ih (by omega) g hg'
    rcases O.foll_ev (t := t) (by omega) hg' with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2 | ⟨e2, -⟩⟩
    · rw [e1, e2]
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ (tgt r α c t g).2 - (plc r α c t g).2 + (palette w.1.col).card + 1 / 2), mul_nonneg b0 hκ]
    · rw [e1, e2]; linarith
    · rw [e1]; exact e2

/-- A target of a leader is at most `2 κ + 2` above its place. -/
theorem Opn.rise (O : Opn r α c e b b' l l' T) : ∀ t ≤ T, (tgt r α c t l').2 ≤ (plc r α c t l').2 + 2 * (palette w.1.col).card + 2 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro t
  induction t with
  | zero => intro _; rw [O.idle]; linarith
  | succ t ih =>
    intro ht
    have h := ih (by omega)
    rcases O.lead_ev (t := t) (by omega) with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2 | ⟨-, e2⟩⟩
    · rw [e1, e2]
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ (plc r α c t l').2 + 2 * (palette w.1.col).card + 2 - (tgt r α c t l').2), mul_nonneg b0 hκ]
    · rw [e1]; linarith
    · rw [e1]; exact e2

/-- Place and target of the leader `l'` are at most `B` above place and target of each follower. -/
def Rel (r : SepERun (axesAt δ) program w.1 w.junk) (α c B : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop := ∀ g, Inner w.1.n (plc r α c t g).1 →
  ((plc r α c t l').2 ≤ (plc r α c t g).2 + B ∧ (plc r α c t l').2 ≤ (tgt r α c t g).2 + B) ∧
    (tgt r α c t l').2 ≤ (plc r α c t g).2 + B ∧ (tgt r α c t l').2 ≤ (tgt r α c t g).2 + B

/-- **A leader is never far above a follower**: with the heights of the frame within `H`, at most `H + 4 κ + 5`, places and targets. -/
theorem Opn.rel (O : Opn r α c e b b' l l' T) (hH0 : 0 ≤ H) (hH : ∀ g, (plc r α c 0 l').2 ≤ (plc r α c 0 g).2 + H) :
    ∀ t ≤ T, Rel r α c (H + 4 * (palette w.1.col).card + 5) l' t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro t
  induction t with
  | zero => intro _ g _; rw [O.idle]; have := hH g; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  | succ t ih =>
    intro ht g hg
    have hg' := O.duo.inner t hg
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih (by omega) g hg'
    have hd := O.drop t (by omega) g hg'
    have hu := O.rise t (by omega)
    -- the follower
    have F : ∀ y : ℝ, y ≤ (plc r α c t g).2 + (H + 4 * (palette w.1.col).card + 5) → y ≤ (tgt r α c t g).2 + (H + 4 * (palette w.1.col).card + 5) →
        (y ≤ (plc r α c t l').2 + 2 * (palette w.1.col).card + 2 ∨ y ≤ (plc r α c t g).2 + 2 * (palette w.1.col).card + 2) →
        y ≤ (plc r α c (t + 1) g).2 + (H + 4 * (palette w.1.col).card + 5) ∧ y ≤ (tgt r α c (t + 1) g).2 + (H + 4 * (palette w.1.col).card + 5) := by
      intro y y1 y2 y3
      rcases O.foll_ev (t := t) (by omega) hg' with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2 | ⟨e2, e3⟩⟩
      · rw [e1, e2]
        refine ⟨?_, y2⟩
        have := le_mix b0 b1 (sub_le_iff_le_add.2 y1) (sub_le_iff_le_add.2 y2)
        linarith
      · rw [e1, e2]; exact ⟨y1, y1⟩
      · rw [e1]; refine ⟨y1, ?_⟩
        have := e3 b' l' (O.duo.lead' t)
        rcases y3 with y3 | y3 <;> linarith
    rcases O.lead_ev (t := t) (by omega) with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2⟩
    · have k1 := F _ (mix_le b0 b1 h1 h3) (mix_le b0 b1 h2 h4) (.inl (mix_le b0 b1 (by linarith) hu))
      rw [e1, e2]
      exact ⟨k1, F _ h3 h4 (.inl hu)⟩
    · rw [e1]
      refine ⟨F _ h1 h2 (.inl (by linarith)), ?_⟩
      rcases e2 with e2 | ⟨e2, e3⟩
      · exact F _ (e2.trans h1) (e2.trans h2) (.inl (by linarith))
      · have := e2 g hg'
        exact F _ (by linarith) (by linarith) (.inr this)

/-! ## A leader far below, or `1/2` outside, ends the start -/

/-- **The end of the start**, by the steps 2 and 3 of `SevenCalledBack`: if the leader `l'` is all the time outside, or `κ + 1` below the follower `g`, and no homecoming is
seen, an open run has less than `N + 2` more epochs. -/
theorem Opn.still (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hg : Inner w.1.n (plc r α c 0 g).1)
    (hq : ∀ t, s ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1)
    (hH : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2) s T) : False := by
  have DD := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h := fun t ht => O.no_wait ht
  obtain ⟨u₂, E₂, u₃, E₃, H₃⟩ := hE
  have g2 : s ≤ u₂ := epochs_le (a := 1) ⟨u₂, E₂, le_rfl⟩
  have g3 : u₂ ≤ u₃ := epochs_le (a := 1) ⟨u₃, E₃, le_rfl⟩
  have g4 := epochs_le H₃
  have hS : ∀ t, s ≤ t → t ≤ T → ∀ i, ¬ Snd w.1.col (plc r α c t) i := fun t t1 t2 i =>
    SevenCalledBack.Duo.none_good DD (DD.inner t hg) (hq t t1 t2) i
  have stop : ∀ f, Inner w.1.n (plc r α c 0 f).1 → ∀ t, u₂ ≤ t → t ≤ T → tgt r α c t f = plc r α c t f ∧ plc r α c t f = plc r α c u₂ f :=
    fun f hf => SevenCalledBack.Duo.foll_stop DD hW hq (DD.inner s hg) (DD.inner s hf) E₂ (by omega)
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Inner w.1.n (plc r α c 0 f).1) (fun f => (plc r α c u₂ f).2)
    ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩⟩
  have hg₀F := (Finset.mem_filter.1 hg₀).2
  have hat : ∀ t, u₂ ≤ t → t ≤ T → ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = (plc r α c u₂ g₀).2 :=
    fun t t1 t2 => ⟨g₀, DD.inner t hg₀F, by rw [(stop g₀ hg₀F t t1 t2).2]⟩
  have hlo : ∀ t, u₂ ≤ t → t ≤ T → ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c u₂ g₀).2 ≤ (plc r α c t f).2 :=
    fun t t1 t2 f hf => by
      have hf' := DD.inner 0 hf
      rw [(stop f hf' t t1 t2).2]
      exact hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf'⟩)
  have h3 : (plc r α c u₃ g₀).2 = (plc r α c u₂ g₀).2 := by rw [(stop g₀ hg₀F u₃ g3 g4).2]
  have hM : 0 ≤ B + 2 * ((palette w.1.col).card : ℝ) + 2 := by linarith
  have w1 := SevenCalledBack.Duo.leader_waits DD hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l') hat hlo
    E₃ H₃ hM (by linarith [((hR u₃ g4).2 g₀ (DD.inner _ hg₀F)).1.1]) (by linarith)
  have w2 := SevenCalledBack.Duo.leader_waits DD.symm hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l) hat hlo
    E₃ H₃ hM (by linarith [((hR u₃ g4).1 g₀ (DD.inner _ hg₀F)).1.1]) (by linarith)
  have foll : ∀ f, Inner w.1.n (plc r α c T f).1 →
      (plc r α c u₂ g₀).2 ≤ (plc r α c T f).2 ∧ (plc r α c u₂ g₀).2 ≤ (tgt r α c T f).2 := fun f hf => by
    have k1 := hlo T (by omega) le_rfl f hf
    refine ⟨k1, ?_⟩
    rw [(stop f (DD.inner 0 hf) T (by omega) le_rfl).1]; exact k1
  refine O.opn T le_rfl (.inr (.inl fun β j hj => ?_))
  rcases DD.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨w2.1.1, w2.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w2.1.2], by linarith [(foll f hf).2, w2.1.2]⟩⟩
  · exact ⟨⟨w1.1.1, w1.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w1.1.2], by linarith [(foll f hf).2, w1.1.2]⟩⟩

/-- Place and target of the leader `l'` are `κ + 1` below place and target of the follower `g`. -/
def Deep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' g : Fin w.1.n) (t : ℕ) : Prop := ∀ y ∈ ({(plc r α c t l').2, (tgt r α c t l').2} : Set ℝ),
  y ≤ (plc r α c t g).2 - (palette w.1.col).card - 1 ∧ y ≤ (tgt r α c t g).2 - (palette w.1.col).card - 1

theorem deep_iff : Deep r α c l' g t ↔
    ((plc r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1 ∧ (plc r α c t l').2 ≤ (tgt r α c t g).2 - (palette w.1.col).card - 1) ∧
    (tgt r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1 ∧ (tgt r α c t l').2 ≤ (tgt r α c t g).2 - (palette w.1.col).card - 1 := by
  unfold Deep; simp

/-- The leader `l'` is `1/2` outside its base line, with its target. -/
def Half (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  offs b' (plc r α c t l').1 = 1 / 2 ∧ offs b' (tgt r α c t l').1 = 1 / 2

/-- In both states no view is good. -/
theorem Opn.lost_bad (O : Opn r α c e b b' l l' T) (hg : Inner w.1.n (plc r α c t g).1) (h : Half r α c b' l' t ∨ Deep r α c l' g t) :
    (0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1) ∧
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ∀ i, ¬ Snd w.1.col (plc r α c t) i := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have h1 : 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1 := by
    rcases h with h | h
    · left; rw [h.1]; norm_num
    · exact .inr (deep_iff.1 h).1.1
  refine ⟨h1, fun ⟨H, hH⟩ => ?_, SevenCalledBack.Duo.none_good O.duo hg h1⟩
  obtain ⟨⟨k1, k2⟩, k3⟩ := hH.2.1 b' l' (O.duo.lead' t)
  rcases h with h | h
  · rw [h.1] at k2; norm_num at k2
  · have := hH.1 g hg
    linarith [(deep_iff.1 h).1.1]

/-- One *Look* of the breaking leader, with the least height `W` of a follower. -/
theorem Opn.bad_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (hS : ¬ Snd w.1.col (plc r α c t) l') : ∃ W, (∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = W) ∧
      (∀ g, Inner w.1.n (plc r α c t g).1 → W ≤ (plc r α c t g).2) ∧ ∃ o₁ h₁ β, 0 ≤ β ∧ β ≤ 1 ∧
      Aim (W - 2 * (palette w.1.col).card - 2) W (offs b' (plc r α c t l').1) (plc r α c t l').2 o₁ h₁ ∧
      offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (o₁ - offs b' (plc r α c t l').1) ∧
      (tgt r α c (t + 1) l').2 = (plc r α c t l').2 + β * (h₁ - (plc r α c t l').2) ∧
      (β = 1 ∨ (δ / α) ^ 2 ≤ (offs b' (tgt r α c (t + 1) l').1 - offs b' (plc r α c t l').1) ^ 2 +
        ((tgt r α c (t + 1) l').2 - (plc r α c t l').2) ^ 2) := by
  obtain ⟨g₁, h₁⟩ := SevenSpan.inner_ex O.duo.n5 (O.duo.cells t)
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Inner w.1.n (plc r α c t f).1) (fun f => (plc r α c t f).2)
    ⟨g₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩⟩
  have h2 := (Finset.mem_filter.1 hg₀).2
  have h3 : ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g₀).2 ≤ (plc r α c t g).2 := fun g hg =>
    hmin g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)
  exact ⟨_, ⟨g₀, h2, rfl⟩, h3, rule_break O.duo.n5 (O.duo.lead' t) O.duo.b0' (O.duo.look hl).2.2 hH (O.no_wait ht) hS ⟨g₀, h2, rfl⟩ h3⟩

/-- A leader `2 κ + 2` below all followers that does not go up is `Deep` below each of them. -/
theorem Opn.deep_of (O : Opn r α c e b b' l l' T) (ht : t ≤ T) {W : ℝ} (h1 : (plc r α c t l').2 ≤ W - 2 * (palette w.1.col).card - 2)
    (h2 : (tgt r α c t l').2 ≤ W - 2 * (palette w.1.col).card - 2) (hg : Inner w.1.n (plc r α c t g).1) (hW : W ≤ (plc r α c t g).2) :
    Deep r α c l' g t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have := O.drop t ht g hg
  exact deep_iff.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Both states last.** -/
theorem Opn.lost_next (O : Opn r α c e b b' l l' T) (ht : t + 1 ≤ T) (hg : Inner w.1.n (plc r α c t g).1) (h : Half r α c b' l' t ∨ Deep r α c l' g t) :
    Half r α c b' l' (t + 1) ∨ Deep r α c l' g (t + 1) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hg' := O.duo.inner (t + 1) hg
  obtain ⟨-, hH, hS⟩ := O.lost_bad hg h
  rcases h with h | h
  · rcases O.duo.one t l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · refine .inl ⟨?_, by rw [e2]; exact h.2⟩
      rw [e1]; show offs b' (_ + β * (_ - _)) = _
      rw [offs_mix O.duo.b0', h.1, h.2]; ring
    · obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e3, e4, -⟩ := O.bad_look (by omega) hl hH (hS l')
      rw [h.1] at hA e3
      rcases hA with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k1, -, k2⟩ | ⟨-, -, k, -⟩
      · norm_num at k
      · norm_num at k
      · right
        rw [k2, sub_self, mul_zero, add_zero] at e4
        exact O.deep_of ht (W := W) (by rw [e2]; exact k1) (by rw [e4]; exact k1) hg' (by rw [e2]; exact hW g hg)
      · left
        exact ⟨by rw [e2]; exact h.1, by rw [e3, k]; ring⟩
  · right
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := deep_iff.1 h
    obtain ⟨k0, k1, k2⟩ : (plc r α c (t + 1) g).2 - (palette w.1.col).card - 1 ≥ min ((plc r α c t g).2 - (palette w.1.col).card - 1)
        ((tgt r α c t g).2 - (palette w.1.col).card - 1) ∧ (tgt r α c (t + 1) g).2 - (palette w.1.col).card - 1 ≥
        min ((plc r α c t g).2 - (palette w.1.col).card - 1) ((tgt r α c t g).2 - (palette w.1.col).card - 1) ∧ True := by
      rcases O.duo.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
      · refine ⟨?_, by rw [e2]; exact min_le_right _ _, trivial⟩
        have h5 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
        have := le_mix b0 b1 (min_le_left ((plc r α c t g).2 - (palette w.1.col).card - 1) ((tgt r α c t g).2 - (palette w.1.col).card - 1))
          (min_le_right ((plc r α c t g).2 - (palette w.1.col).card - 1) ((tgt r α c t g).2 - (palette w.1.col).card - 1))
        rw [h5]; show min _ _ ≤ _; linarith
      · rw [e2]
        refine ⟨min_le_left _ _, ?_, trivial⟩
        rcases rule_foll O.duo.n5 (O.duo.cells t) hg hT with ⟨h, -⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
        · exact absurd h hH
        · exact absurd ⟨h, h'⟩ (O.no_wait (by omega))
        · rw [h]; exact min_le_left _ _
        · linarith [(h.1 b' l' (O.duo.lead' t)).2 g hg]
    obtain ⟨m1, m2⟩ : (plc r α c (t + 1) l').2 ≤ min ((plc r α c t g).2 - (palette w.1.col).card - 1) ((tgt r α c t g).2 - (palette w.1.col).card - 1) ∧
        (tgt r α c (t + 1) l').2 ≤ min ((plc r α c t g).2 - (palette w.1.col).card - 1) ((tgt r α c t g).2 - (palette w.1.col).card - 1) := by
      rcases O.duo.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e2]
        refine ⟨?_, le_min h3 h4⟩
        rw [e1]; exact mix_le b0 b1 (le_min h1 h2) (le_min h3 h4)
      · rw [e2]
        exact ⟨le_min h1 h2, (O.duo.bad_mono hl ⟨hH, hS l'⟩).2.trans (le_min h1 h2)⟩
    exact deep_iff.2 ⟨⟨m1.trans k0, m1.trans k1⟩, m2.trans k0, m2.trans k1⟩

/-- **Such a leader ends the start**: from then on an open run has less than `N + 2` epochs. -/
theorem Opn.lost_end (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hg : Inner w.1.n (plc r α c 0 g).1) (h : Half r α c b' l' s ∨ Deep r α c l' g s)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2) s T) : False := by
  have key : ∀ t, s ≤ t → t ≤ T → Half r α c b' l' t ∨ Deep r α c l' g t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih => exact fun h1 => O.lost_next h1 (O.duo.inner t hg) (ih (by omega))
  exact O.still hB0 hR hg (fun t h1 h2 => (O.lost_bad (O.duo.inner t hg) (key t h1 h2)).1)
    (fun t h1 h2 => (O.lost_bad (O.duo.inner t hg) (key t h1 h2)).2.1) hN hE

/-! ## The leg of a break, up to the next *Look* of the leader -/

/-- **The leg**: after a *Look* at `t` the leader keeps its target up to its next *Look*, which is in the next epoch and at that target.  Meanwhile it is on
the straight way there. -/
theorem leg (D : Duo r α c e b b' l l') (hl : r.Looks t l') (E : r.Epoch (t + 1) u) : ∃ v, t < v ∧ v < u ∧ r.Looks v l' ∧
    plc r α c v l' = tgt r α c (t + 1) l' ∧ tgt r α c v l' = tgt r α c (t + 1) l' ∧ ∀ τ, t < τ → τ ≤ v →
      ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c τ l' = partWay (plc r α c t l') (tgt r α c (t + 1) l') γ := by
  obtain ⟨q, _, q1, q2, q3, q4, -⟩ := E.2 l'
  have hex : ∃ v, t < v ∧ r.Looks v l' := ⟨q, by omega, q4⟩
  obtain ⟨v, ⟨g1, g2⟩, hmin⟩ : ∃ v, (t < v ∧ r.Looks v l') ∧ ∀ τ, t < τ → τ < v → ¬ r.Looks τ l' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun τ h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩
  have hv : v ≤ q := by
    by_contra h
    exact hmin q (by omega) (by omega) q4
  have way : ∀ τ, t < τ → τ ≤ v → tgt r α c τ l' = tgt r α c (t + 1) l' ∧
      ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c τ l' = partWay (plc r α c t l') (tgt r α c (t + 1) l') γ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, 0, le_rfl, zero_le_one, by rw [(D.look hl).2.1]; exact SevenRowGroups.part_zero.symm⟩
    | succ τ hτ ih =>
      have hτ' : t < τ := hτ
      intro h1
      obtain ⟨i1, γ, c0, c1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
      · refine ⟨by rw [e2, i1], γ + β * (1 - γ), by nlinarith, by nlinarith, ?_⟩
        rw [e1, i1, i2]
        unfold partWay
        refine Prod.ext ?_ ?_ <;> simp only <;> ring
      · exact absurd h (hmin τ hτ' (by omega))
  exact ⟨v, g1, by omega, g2, (D.look g2).1.symm.trans (way v g1 le_rfl).1, (way v g1 le_rfl).1, fun τ h1 h2 => (way τ h1 h2).2⟩

/-- **While a leader stays on one vertical line off its base column, some follower of its half is not called at all.**  Off the base column a leader calls one
follower only; outside it calls none. -/
theorem Opn.kept (O : Opn r α c e b b' l l' T) (hsT : v ≤ T) (hx : ∀ τ, s ≤ τ → τ ≤ v → (plc r α c τ l').1 = (plc r α c s l').1)
    (h0 : offs b' (plc r α c s l').1 ≠ 0) : ∃ g, Inner w.1.n (plc r α c 0 g).1 ∧
      ∀ τ, s ≤ τ → τ < v → r.Looks τ g → tgt r α c (τ + 1) g = plc r α c τ g := by
  have D := O.duo
  have hne : (plc r α c s l').1 ≠ b' := fun h => h0 (by rw [h, SevenOver.offs_self])
  obtain ⟨f, f', hff, ⟨hf, of⟩, hf', of'⟩ := SevenMixed.two_foll D.n5 D.even (D.cells s) (D.lead' s).1
  have key : ∀ g, Inner w.1.n (plc r α c s g).1 → Own b' (plc r α c s g).1 →
      (∃ g, Inner w.1.n (plc r α c 0 g).1 ∧ ∀ τ, s ≤ τ → τ < v → r.Looks τ g → tgt r α c (τ + 1) g = plc r α c τ g) ∨
      ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ (plc r α c s l').1 = (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c s g).1 k).1 := by
    intro g hg og
    by_cases hm : ∃ τ, s ≤ τ ∧ τ < v ∧ Moved (palette w.1.col).card (plc r α c τ) g (tgt r α c (τ + 1) g)
    · obtain ⟨τ, h1, h2, -, -, h3⟩ := hm
      have ecol := D.column τ hg
      obtain ⟨Ξ, k, k1, k2, k3⟩ := (h3 b' l' (D.lead' τ) D.b0' (by rw [ecol]; exact og)).2 (by rw [hx τ h1 h2.le]; exact hne)
      rw [hx τ h1 h2.le, ecol] at k3
      exact .inr ⟨Ξ, k, k1, k2, k3⟩
    · refine .inl ⟨g, D.inner 0 hg, fun τ h1 h2 hlk => ?_⟩
      rcases rule_foll D.n5 (D.cells τ) (D.inner τ hg) (D.look hlk).2.2 with ⟨-, h'⟩ | ⟨h', hW, -⟩ | ⟨-, h' | h'⟩
      · exact h'
      · exact absurd ⟨h', hW⟩ (O.no_wait (by omega))
      · exact h'
      · exact absurd ⟨τ, h1, h2, h'⟩ hm
  have hon : ∀ g, Inner w.1.n (plc r α c s g).1 → OnCol w.1.n (plc r α c s g).1 := fun g hg =>
    ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells s) hg⟩
  rcases key f hf of with h | ⟨Ξ, k, k1, k2, k3⟩
  · exact h
  rcases key f' hf' of' with h | ⟨Ξ', k', k1', k2', k3'⟩
  · exact h
  exact absurd (sig_col (D.lead' s).1 (hon f hf) of hf.foll (hon f' hf') of' hf'.foll k1 k2 k1' k2' (k3.symm.trans k3')) hff

/-- The least height of a follower is `W`. -/
def Least (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (W : ℝ) : Prop :=
  (∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = W) ∧ ∀ g, Inner w.1.n (plc r α c t g).1 → W ≤ (plc r α c t g).2

/-- **The leg that begins at `t` is finished**: it ends `1/2` outside; or it begins `2 κ + 2` below all followers; or it is a dive, straight down, to `2 κ + 2` below the
lowest follower, and not on the base column. -/
def Finished (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  offs b' (tgt r α c (t + 1) l').1 = 1 / 2 ∨ ∃ W, Least r α c t W ∧ ((plc r α c t l').2 ≤ W - 2 * (palette w.1.col).card - 2 ∨
    (offs b' (plc r α c t l').1 ≠ 0 ∧ (tgt r α c (t + 1) l').1 = (plc r α c t l').1 ∧ (tgt r α c (t + 1) l').2 = W - 2 * (palette w.1.col).card - 2))

/-- **A dive on the base column**: straight down to `2 κ + 2` below the lowest follower.  It is the one finished leg about which nothing is proved here. -/
def Plumb (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  offs b' (plc r α c t l').1 = 0 ∧ (tgt r α c (t + 1) l').1 = (plc r α c t l').1 ∧ ∃ W, Least r α c t W ∧
    (tgt r α c (t + 1) l').2 = W - 2 * (palette w.1.col).card - 2

/-- **The leg that begins at `t` is cut short** by the scheduler, after at least the least move `δ / α`: straight down, and still above the end of the dive, `2 κ + 2` below
the lowest follower; or level and outwards, and still less than `1/2` outside. -/
def Cut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ((tgt r α c (t + 1) l').1 = (plc r α c t l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 - δ / α ∧
      ∃ W, Least r α c t W ∧ W - 2 * (palette w.1.col).card - 2 < (tgt r α c (t + 1) l').2) ∨
    ((tgt r α c (t + 1) l').2 = (plc r α c t l').2 ∧ offs b' (plc r α c t l').1 + δ / α ≤ offs b' (tgt r α c (t + 1) l').1 ∧
      offs b' (tgt r α c (t + 1) l').1 < 1 / 2)

/-- **Item 1, the new target of a leader that breaks is a break leg**, for a leader that is not exactly `2/5` outside: finished, or a dive on the base column, or cut
short by at least one least move. -/
theorem Opn.break_leg (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hb : SevenLooseOver.Breaks r α c t l') (h25 : offs b' (plc r α c t l').1 ≠ 2 / 5) :
    Finished r α c b' l' t ∨ Plumb r α c b' l' t ∨ Cut r α c b' l' t := by
  have hρ := O.duo.step_pos
  obtain ⟨hl, hS, hH, -⟩ := hb
  obtain ⟨W, hW1, hW2, o₁, h₁, β, b0, b1, hA, e3, e4, hd⟩ := O.bad_look ht hl hH hS
  have hW : Least r α c t W := ⟨hW1, hW2⟩
  rcases hA with ⟨k, -⟩ | ⟨k, -, k1, k2⟩ | ⟨k1, -, -⟩ | ⟨-, k, k1, k2⟩
  · exact absurd k h25
  · rw [k2, sub_self, mul_zero, add_zero] at e4
    rcases hd with rfl | hd
    · exact .inl (.inl (by rw [e3, k1]; ring))
    by_cases h2 : offs b' (tgt r α c (t + 1) l').1 = 1 / 2
    · exact .inl (.inl h2)
    refine .inr (.inr (.inr ⟨e4, ?_, lt_of_le_of_ne ?_ h2⟩))
    · rw [e4, sub_self, zero_pow two_ne_zero, add_zero] at hd
      have h3 : 0 ≤ offs b' (tgt r α c (t + 1) l').1 - offs b' (plc r α c t l').1 := by
        rw [e3, k1]; nlinarith
      linarith [SevenCalledBack.root hρ h3 hd]
    · rw [e3, k1]; nlinarith
  · exact .inl (.inr ⟨W, hW, .inl k1⟩)
  · have e5 : (tgt r α c (t + 1) l').1 = (plc r α c t l').1 := SevenReturns.offs_inj O.duo.b0' (by rw [e3, k1]; ring)
    by_cases e6 : (tgt r α c (t + 1) l').2 = W - 2 * (palette w.1.col).card - 2
    · by_cases h0 : offs b' (plc r α c t l').1 = 0
      · exact .inr (.inl ⟨h0, e5, W, hW, e6⟩)
      · exact .inl (.inr ⟨W, hW, .inr ⟨h0, e5, e6⟩⟩)
    rcases hd with rfl | hd
    · exact absurd (by rw [e4, k2]; ring) e6
    · refine .inr (.inr (.inl ⟨e5, ?_, W, hW, lt_of_le_of_ne (by rw [e4, k2]; nlinarith) (Ne.symm e6)⟩))
      rw [e5, sub_self, zero_pow two_ne_zero, zero_add] at hd
      have h3 : 0 ≤ (plc r α c t l').2 - (tgt r α c (t + 1) l').2 := by
        rw [e4, k2]; nlinarith
      linarith [SevenCalledBack.root hρ h3 (by nlinarith)]

/-- **Item 1, the end of a finished leg**: the leader's next *Look* `v` is in the next epoch, it stands at its target, and it is `1/2` outside or `κ + 1` below place and target
of some follower. -/
theorem Opn.leg_end (O : Opn r α c e b b' l l' T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (hf : Finished r α c b' l' t) (E : r.Epoch (t + 1) u) (hu : u ≤ T) : ∃ v, t < v ∧ v < u ∧ plc r α c v l' = tgt r α c (t + 1) l' ∧
      tgt r α c v l' = tgt r α c (t + 1) l' ∧ ∃ g, Inner w.1.n (plc r α c 0 g).1 ∧ (Half r α c b' l' v ∨ Deep r α c l' g v) := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨v, h1, h2, h3, h4, h5, h6⟩ := leg D hl E
  refine ⟨v, h1, h2, h4, h5, ?_⟩
  have e2 := (D.look hl).2.1
  rcases hf with hf | ⟨W, ⟨⟨g₀, hg₀, -⟩, hW⟩, hf | ⟨h0, hf1, hf2⟩⟩
  · obtain ⟨g₀, hg₀⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    exact ⟨g₀, hg₀, .inl ⟨by rw [h4]; exact hf, by rw [h5]; exact hf⟩⟩
  · -- the leader is deep already
    have hg := D.inner (t + 1) hg₀
    have k := O.deep_of (t := t + 1) (g := g₀) (by omega) (W := W) (by rw [e2]; exact hf) ((D.bad_mono hl ⟨hH, hS⟩).2.trans hf) hg
      (by rw [e2]; exact hW g₀ hg₀)
    have key : ∀ τ, t + 1 ≤ τ → τ ≤ T → Half r α c b' l' τ ∨ Deep r α c l' g₀ τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => .inr k
      | succ τ hτ ih => exact fun h1 => O.lost_next h1 (D.inner τ hg) (ih (by omega))
    exact ⟨g₀, D.inner 0 hg₀, key v h1 (by omega)⟩
  · -- a dive off the base column: one follower of the half is not called
    have hx : ∀ τ, t ≤ τ → τ ≤ v → (plc r α c τ l').1 = (plc r α c t l').1 := fun τ k1 k2 => by
      rcases k1.eq_or_lt with rfl | k1
      · rfl
      obtain ⟨γ, -, -, h⟩ := h6 τ k1 k2
      rw [h]; show _ + γ * (_ - _) = _
      rw [hf1]; ring
    obtain ⟨g, hg, hk⟩ := O.kept (s := t) (v := v) (by omega) hx h0
    have k1 := hW g (D.inner t hg)
    have k2 := O.drop t (by omega) g (D.inner t hg)
    have k3 := D.keeps (a := t) (a₁ := v) (g := g) (v := W - (palette w.1.col).card - 1 / 2) (by linarith) (by linarith)
      (fun τ m1 m2 m3 m4 => by rw [hk τ m1 m2 m3]; exact m4) v h1.le le_rfl
    refine ⟨g, hg, .inr (deep_iff.2 ?_)⟩
    rw [h4, h5, hf2]
    exact ⟨⟨by linarith [k3.1], by linarith [k3.2]⟩, by linarith [k3.1], by linarith [k3.2]⟩

theorem Opn.mono (O : Opn r α c e b b' l l' T) (h : t ≤ T) : Opn r α c e b b' l l' t := ⟨O.duo, O.frame, fun s hs => O.opn s (hs.trans h)⟩

/-- A finished leg and `N + 3` epochs do not fit into an open run. -/
theorem Opn.finished_end (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') (hf : Finished r α c b' l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) : False := by
  obtain ⟨u, E, hE⟩ := hE
  obtain ⟨v, -, h2, -, -, g, hg, h⟩ := O.leg_end hl hH hS hf E (epochs_le hE)
  exact O.lost_end hB0 hR hg h hN (epochs_earlier h2.le hE)

/-! ## A leader inside, between two good views -/

/-- A leader inside without good views does not stay on one vertical line for long. -/
theorem Opn.line_end {N₁ : ℕ} (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hS : ∀ t, s ≤ t → t < T → r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') (h0 : offs b' (plc r α c s l').1 < 0)
    (hx : ∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ l').1 = (plc r α c s l').1)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hN₁ : B + (palette w.1.col).card + 2 ≤ N₁ * (δ / α))
    (hE : r.EpochsBetween (N₁ + (N + 2) + 1 + 1) s T) : False := by
  have D := O.duo
  obtain ⟨u₀, E₀, u₁, E₁, hE⟩ := hE
  obtain ⟨u₂, H₂, H₃⟩ := epochs_add N₁ hE
  have g0 : s ≤ u₀ := E₀.1
  have g1 : u₀ ≤ u₁ := E₁.1
  have g2 := epochs_le H₂
  have g3 := epochs_le H₃
  obtain ⟨g, hg, hk⟩ := O.kept (s := s) (v := T) le_rfl hx h0.ne
  have hH : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H := fun t t1 t2 ⟨H, hH⟩ => by
    have := (hH.2.1 b' l' (D.lead' t)).1.1
    rw [hx t t1 t2] at this
    linarith
  -- the follower `g` comes to rest
  have hstep : ∀ t, s ≤ t → t < T → tgt r α c t g = plc r α c t g →
      tgt r α c (t + 1) g = plc r α c (t + 1) g ∧ plc r α c (t + 1) g = plc r α c t g := fun t h1 h2 h => by
    rcases D.one t g with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have e3 : plc r α c (t + 1) g = plc r α c t g := by
        rw [e1, h]; unfold partWay
        refine Prod.ext ?_ ?_ <;> simp
      exact ⟨by rw [e2, h, e3], e3⟩
    · exact ⟨by rw [hk t h1 h2 hl, e2], by rw [e2]⟩
  have hrest : tgt r α c u₀ g = plc r α c u₀ g :=
    SevenCalledBack.after (P := fun t => tgt r α c t g = plc r α c t g) E₀ g fun t h1 h2 h => by
      rcases h with h | h
      · exact (hstep t h1 (by omega) h).1
      · show tgt r α c (t + 1) g = plc r α c (t + 1) g
        rw [hk t h1 (by omega) h, (D.look h).2.1]
  have hV : ∀ t, u₀ ≤ t → t ≤ T → tgt r α c t g = plc r α c t g ∧ plc r α c t g = plc r α c u₀ g := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨hrest, rfl⟩
    | succ t ht ih =>
      intro h3
      obtain ⟨k1, k2⟩ := ih (by omega)
      obtain ⟨k3, k4⟩ := hstep t (by omega) (by omega) k1
      exact ⟨k3, k4.trans k2⟩
  obtain ⟨a, d, sa, ad, du, hla, -⟩ := E₁.2 l'
  have low := SevenCalledBack.Duo.bad_out D (s := u₀) (T := T) (V := (plc r α c u₀ g).2) (fun t t1 t2 hlk => ⟨hH t (by omega) t2.le, hS t (by omega) t2 hlk⟩)
    (fun t ht => O.no_wait ht) (D.inner u₀ hg) (fun t t1 t2 => by rw [(hV t t1 t2).2]) sa hla (by omega) H₂ (by omega) (by
      have := ((hR u₁ (by omega)).2 g (D.inner u₁ hg)).1.1
      rw [(hV u₁ g1 (by omega)).2] at this
      linarith)
  refine O.still hB0 hR hg (s := u₂) (fun t t1 t2 => ?_) (fun t t1 t2 => hH t (by omega) t2) hN H₃
  rw [(hV t (by omega) t2).2]
  exact low t t1 t2

/-- **The count.**  A leader that stays inside, off its base column, and has no good view from its *Look* at `a` on: `K` least moves outwards bring it to its base
column, and each takes at most `N₁ + N + 5` epochs. -/
theorem Opn.inside_end {N₁ : ℕ} (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hN₁ : B + (palette w.1.col).card + 2 ≤ N₁ * (δ / α)) :
    ∀ (K a : ℕ), r.Looks a l' → (∀ t, a ≤ t → t ≤ T → offs b' (plc r α c t l').1 < 0) →
      (∀ t, a ≤ t → t < T → r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') → 0 ≤ offs b' (plc r α c a l').1 + K * (δ / α) →
      r.EpochsBetween (K * (N₁ + N + 5) + (N + 3)) a T → False := by
  have D := O.duo
  have hρ := D.step_pos
  intro K
  induction K with
  | zero =>
    intro a _ hin _ h0 hE
    have := hin a le_rfl (epochs_le hE)
    push_cast at h0
    linarith
  | succ K ih =>
    intro a ha hin hS h0 hE
    rw [show (K + 1) * (N₁ + N + 5) + (N + 3) = (N₁ + (N + 2) + 1 + 1) + (K * (N₁ + N + 5) + (N + 3) + 1) by ring] at hE
    obtain ⟨s₁, F₁, u, F₂, F₃⟩ := epochs_add _ hE
    have m1 := epochs_le F₁
    have m2 : s₁ ≤ u := F₂.1
    have m3 := epochs_le F₃
    have hH : ∀ t, a ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H := fun t t1 t2 ⟨H, hH⟩ => by
      linarith [(hH.2.1 b' l' (D.lead' t)).1.1, hin t t1 t2]
    have hB : ∀ t, a ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' :=
      fun t t1 t2 hlk => ⟨hH t t1 t2.le, hS t t1 t2 hlk⟩
    -- some *Look* gives a target off the line
    obtain ⟨t, t1, t2, hl, hne⟩ : ∃ t, a ≤ t ∧ t < s₁ ∧ r.Looks t l' ∧ (tgt r α c (t + 1) l').1 ≠ (plc r α c t l').1 := by
      by_contra hno
      push Not at hno
      have key : ∀ t, a ≤ t → t ≤ s₁ → (plc r α c t l').1 = (plc r α c a l').1 ∧ (tgt r α c t l').1 = (plc r α c a l').1 := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact fun _ => ⟨rfl, by rw [(D.look ha).1]⟩
        | succ t ht ih =>
          intro h1
          obtain ⟨i1, i2⟩ := ih (by omega)
          rcases D.one t l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
          · rw [e1, e2]
            refine ⟨?_, i2⟩
            show _ + β * (_ - _) = _
            rw [i1, i2]; ring
          · rw [hno t ht (by omega) hl, e2]; exact ⟨i1, i1⟩
      exact (O.mono (t := s₁) (by omega)).line_end hB0 (fun t ht => hR t (by omega)) (fun t h1 h2 => hS t h1 (by omega)) (hin a le_rfl (by omega))
        (fun τ h1 h2 => (key τ h1 h2).1) hN hN₁ F₁
    have hbr : SevenLooseOver.Breaks r α c t l' := ⟨hl, (hB t t1 (by omega) hl).2, (hB t t1 (by omega) hl).1, O.no_wait (by omega)⟩
    have E' : r.EpochsBetween (K * (N₁ + N + 5) + (N + 3) + 1) (t + 1) T := epochs_earlier (s := s₁) (by omega) ⟨u, F₂, F₃⟩
    rcases O.break_leg (by omega) hbr (by linarith [hin t t1 (by omega)]) with hf | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · -- a finished leg ends the start
      rw [show K * (N₁ + N + 5) + (N + 3) + 1 = (N + 2 + 1) + (K * (N₁ + N + 5) + 1) by ring] at E'
      obtain ⟨u', G₁, G₂⟩ := epochs_add _ E'
      have := epochs_le G₂
      exact (O.mono (t := u') this).finished_end hB0 (fun t ht => hR t (by omega)) hl hbr.2.2.1 hbr.2.1 hf hN G₁
    · linarith [hin t t1 (by omega)]
    · exact hne h
    · -- a move outwards
      obtain ⟨u', G₁, G₂⟩ := E'
      obtain ⟨v, v1, v2, v3, v4, -, -⟩ := leg D hl G₁
      have := epochs_le G₂
      have mon := (D.both_run hB (o := offs b' (plc r α c a l').1) (h := (plc r α c a l').2) (by linarith [hin a le_rfl (by omega)]) le_rfl
        (by rw [(D.look ha).1]) (by rw [(D.look ha).1]) le_rfl le_rfl t t1 (by omega)).1.1
      refine ih v v3 (fun τ h1 => hin τ (by omega)) (fun τ h1 => hS τ (by omega)) ?_ (epochs_earlier v2.le G₂)
      rw [v4]
      push_cast at h0
      linarith

/-- **A leader outside ends the start, or a homecoming is seen**: place and target outside, no homecoming, and an open run has less than `N + 2` more epochs. -/
theorem Opn.outside_end (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (h : 0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1) (hH : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2) s T) : False := by
  have D := O.duo
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have key : ∀ t, s ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih =>
      intro h1
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e2]
        refine ⟨?_, i2⟩
        rw [e1]; show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        exact (lt_min i1 i2).trans_le (le_mix b0 b1 (min_le_left _ _) (min_le_right _ _))
      · rw [e2]
        exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨hH t ht (by omega), out_not_snd (D.lead' t) i1 D.b0' l'⟩).1⟩
  exact O.still hB0 hR hg (fun t h1 h2 => .inl (key t h1 h2).1) hH hN hE

/-! ## The statements about runs -/

/-- The two leaders are at most `H` above each follower in the frame. -/
def Low (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (l l' : Fin w.1.n) : Prop :=
  0 ≤ H ∧ ∀ g, (plc r α c 0 l).2 ≤ (plc r α c 0 g).2 + H ∧ (plc r α c 0 l').2 ≤ (plc r α c 0 g).2 + H

theorem Low.symm (h : Low r α c H l l') : Low r α c H l' l := ⟨h.1, fun g => (h.2 g).symm⟩

theorem Opn.rels (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') : 0 ≤ H + 4 * ((palette w.1.col).card : ℝ) + 5 ∧
    ∀ t ≤ T, Rel r α c (H + 4 * (palette w.1.col).card + 5) l t ∧ Rel r α c (H + 4 * (palette w.1.col).card + 5) l' t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  exact ⟨by linarith [hH.1], fun t ht => ⟨O.symm.rel hH.1 (fun g => (hH.2 g).1) t ht, O.rel hH.1 (fun g => (hH.2 g).2) t ht⟩⟩

/-- **Item 2: what follows a break.**  Every even team of at least six robots, at any time `t` of a run from a frame: if a leader that is not exactly `2/5` outside breaks at `t`,
the start is over at most `N + 3` epochs later, or the leg was cut short by the scheduler, or it was a dive on the base column.  `N` depends on `H`, the number of
colours and `δ / α` only. -/
theorem over_after_break (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hb : SevenLooseOver.Breaks r α c t l') (h25 : offs b' (plc r α c t l').1 ≠ 2 / 5)
    (hE : r.EpochsBetween (N + 3) (t + 1) T) : (∃ u ≤ T, Over r α c u) ∨ Plumb r α c b' l' t ∨ Cut r α c b' l' t := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have := epochs_le hE
  rcases O.break_leg (by omega) hb h25 with h | h
  · exact (O.finished_end hB0 hR hb.1 hb.2.2.1 hb.2.1 h (by linarith) hE).elim
  · exact .inr h

/-- **Item 2: breaks do not go on without good views.**  Every even team of at least six robots, from any time `s` of a run from a frame: within
`K (N₁ + N + 5) + N + 4` epochs the start is over, or the leader `l'` has a good view at a *Look*, or it is on its base column or outside.  `K δ / α ≥ 1/3`. -/
theorem good_or_column {N₁ K : ℕ} (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hN₁ : H + 5 * (palette w.1.col).card + 7 ≤ N₁ * (δ / α))
    (hK : 1 / 3 ≤ K * (δ / α)) (hE : r.EpochsBetween (K * (N₁ + N + 5) + (N + 3) + 1) s T) : (∃ u ≤ T, Over r α c u) ∨
      (∃ t, s ≤ t ∧ t < T ∧ r.Looks t l' ∧ Snd w.1.col (plc r α c t) l') ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ 0 ≤ offs b' (plc r α c t l').1 := by
  by_contra hno
  obtain ⟨hO, hno⟩ := not_or.1 hno
  obtain ⟨hS, hx⟩ := not_or.1 hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  obtain ⟨u, E, hE⟩ := hE
  obtain ⟨a, d, sa, ad, du, hla, -⟩ := E.2 l'
  exact O.inside_end hB0 hR (N := N) (N₁ := N₁) (by linarith) (by linarith) K a hla
    (fun t h1 h2 => not_le.1 fun h => hx ⟨t, by omega, h2, h⟩) (fun t h1 h2 h3 h4 => hS ⟨t, by omega, h2, h3, h4⟩)
    (by linarith [(lead_offs (D.lead' a) D.b0').1]) (epochs_earlier (by omega) hE)

/-- **A leader outside**, place and target: within `N + 2` epochs the start is over or the places are a homecoming at some time. -/
theorem over_or_home (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (h : 0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1)
    (hE : r.EpochsBetween (N + 2) s T) : (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ ∃ H, HomeX (plc r α c t) H := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  exact O.outside_end hB0 hR h (fun t h1 h2 h3 => hx ⟨t, h1, h2, h3⟩) (by linarith) hE

/-- **Which pending targets a leg can leave behind.**  If a follower `g` gets a new target at `τ` in an open run, the place of the leader `l'` is at most `κ + 1` below and
`κ + 2` above that of `g`, and the target is at most `κ + 1/2` below `g`. -/
theorem Opn.called_near (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (hz : tgt r α c (t + 1) g ≠ plc r α c t g) : (plc r α c t g).2 - (palette w.1.col).card - 1 ≤ (plc r α c t l').2 ∧
      (plc r α c t l').2 ≤ (plc r α c t g).2 + (palette w.1.col).card + 2 ∧ (plc r α c t g).2 - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (t + 1) g).2 := by
  obtain ⟨-, e2, hT⟩ := O.duo.look hl
  obtain ⟨X, h1, h2⟩ := foll_band hg hT (O.no_wait ht) hz
  have h3 := h1 g hg
  have h4 := h2 b' l' (O.duo.lead' t)
  refine ⟨by linarith [h3.2, h4.1], by linarith [h3.1, h4.2], ?_⟩
  rcases rule_foll O.duo.n5 (O.duo.cells t) hg hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
  · exact absurd h hz
  · exact absurd ⟨h, h'⟩ (O.no_wait ht)
  · exact absurd h hz
  · exact h.2.1

/-- During a leg inside, off the base column, every sound view has a height within `1/3` of the leader's place. -/
theorem leg_height (D : Duo r α c e b b' l l') (h0 : offs b' (plc r α c t l').1 < 0) {i : Fin w.1.n} {y X : ℝ} {S : GridView w.1.m}
    (hV : Shows w.1.col (plc r α c t) i y S) (hX : InService w.1.n (palette w.1.col) S X ∨ InFinal w.1.n (palette w.1.col) S X) :
    |(plc r α c t l').2 - y - X| ≤ 1 / 3 := by
  have := (reach_disc D.b0' (view_reach D.b0' (D.lead' t) h0 hV hX)).1
  simp only at this
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (offs b' (plc r α c t l').1)], by nlinarith [sq_nonneg (offs b' (plc r α c t l').1)]⟩

/-- **An idle start**, both leaders inside and off their base columns, every even team of at least six robots: after `N + 4` epochs the start is over, or the
first break leg, before which both leaders rest, was cut short. -/
theorem idle_over_or_cut (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hI : SevenLooseOver.Inside r α c b l 0) (hoff : (plc r α c 0 l').1 ≠ b')
    (hE : r.EpochsBetween (N + 3 + 1) 0 T) : (∃ u ≤ T, Over r α c u) ∨
      ∃ t ≤ T, SevenLooseOver.Quiet r α c 0 t ∧ ((SevenLooseOver.Breaks r α c t l ∧ Cut r α c b l t) ∨ (SevenLooseOver.Breaks r α c t l' ∧ Cut r α c b' l' t)) := by
  obtain ⟨u, E, hE⟩ := hE
  have huT := epochs_le hE
  have h0 : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]
  obtain ⟨t, -, h2, Q, h4 | ⟨β, q, hq, h4⟩ | h4⟩ := SevenLooseOver.over_or_breaks D hn h0 hI E
  · exact .inl ⟨t, by omega, h4⟩
  · have K := Q.keeps D t (Nat.zero_le _) le_rfl
    have neg : ∀ β q, Leads (plc r α c 0) β q → β ≠ 0 → (plc r α c 0 q).1 ≠ β → offs β (plc r α c t q).1 < 0 := fun β q hq h0 hne => by
      rw [(K β q hq).1]
      exact lt_of_le_of_ne (hI.near β q hq).2 fun h => hne (SevenOver.offs_zero h)
    have E' := epochs_earlier (s' := t + 1) (by omega) hE
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have k := neg β q (D.lead 0) D.b0 hI.off
      rcases over_after_break D.symm hF hH.symm hN h4 (by linarith) E' with h | h | h
      · exact .inl h
      · linarith [h.1]
      · exact .inr ⟨t, by omega, Q, .inl ⟨h4, h⟩⟩
    · have k := neg β q (D.lead' 0) D.b0' hoff
      rcases over_after_break D hF hH hN h4 (by linarith) E' with h | h | h
      · exact .inl h
      · linarith [h.1]
      · exact .inr ⟨t, by omega, Q, .inr ⟨h4, h⟩⟩
  · exact absurd h4.1 hoff

/-- The numbers `N`, `N₁` and `K` of the theorems above exist. -/
theorem count_exists (D : Duo r α c e b b' l l') (A : ℝ) : ∃ N : ℕ, A + 2 * (δ / α) ≤ N * (δ / α) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((A + 2 * (δ / α)) / (δ / α))
  exact ⟨N, (div_le_iff₀ D.step_pos).1 hN⟩

end runs

end SevenLooseBreak

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
