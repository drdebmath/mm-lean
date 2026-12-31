module

public import MobilityMatters.Survey.Separation.Async.SevenPoorHalf
public import MobilityMatters.Survey.Separation.Async.SevenRiseEven

/-!
# Seventh revision for `separation/async`: a chain of wrong signals can go on only while the team sinks

Hub task 7340, which continues 7333 (`Async/SevenPoorHalf.lean`), its item (2).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST SIGNAL on
p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here
says that the paper is right or wrong.  The paper has no statement of this form; all statements below are ours.  No survey row is booked.

`κ` is the number of colours, `A` the greatest height of a follower at the start of the run; heights are in grid units.  A *link* is a signal that tells
a no-caller a greater rank than its own (`SevenPoorHalf.Told`), read under a level `Y`.

| source | Lean (`SevenPoorChain.`) | status |
|---|---|---|
| p. 187, the signals: while a link is read under `Y`, all followers of the team are at most on `Y` | `all_under` | PROVED |
| ours: `q` links back, `2 q + 2` epochs after `s`: an older link, `7/6 q` higher | `links` | PROVED (CONDITIONAL: `Field`, own ranks in this half, three no-callers) |
| ours, item (1), the bound from above: every link has `Y ≤ A + κ + 1`, at any time | `level_top` | PROVED (CONDITIONAL: `Field`, three no-callers; a run from a frame) |
| ours, item (1), the number of links: `2 q + 2` epochs after `s` every link has `Y ≤ A + κ + 1 - 7/6 q` | `links_end` | PROVED (CONDITIONAL: `Field`, own ranks in this half, three no-callers; a run from a frame) |
| ours, item (3) in part, no `Clean`: for every `q`, late signals are right and held after `2 q + 16` epochs, or all followers were at most on `A + κ + 1 - 7/6 q` at one time | `held_or_sunk` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks on the stretch), even `n ≥ 12`, any number of colours, all teams |
| ours, item (3) in part: if at every time some follower is above `B`, late signals are right and held; the number of epochs depends on `A - B` | `held_above` | PROVED (CONDITIONAL: the same, and the bound `B` from below), even `n ≥ 12` |
| ours, for item (2), at most three colours: four epochs after `s` every link has an older one to a no-caller of rank 1, in a half with two no-callers of rank 1 | `older_low`, `older_first` | PROVED (CONDITIONAL: `older_low`: `Stretch`; `older_first`: `Field`, own ranks in this half, three no-callers) |
| ours, item (1), an exact chain with two links | none | NOT FOUND by the search below; neither proved nor refuted |
| ours, item (2): the field `Firm.core` for three colours in a half that is not `Rich`, or `Clean` after a fixed number of epochs | none | OPEN, neither proved nor refuted |

**The hypotheses.**  `Field`, `Seen`, `Inside`, *own ranks* (`OwnRank` for every last signal of the stretch) and *no-caller* are those of
`SevenPoorHalf.lean`; that `Seen`, `Inside` and own ranks hold late is not proved.  `StartsUnder A` only names the number `A`.  The bound `B` of `held_above`
is a hypothesis on the run: that a team does not sink without bound before the start is over is not proved here.  `LateOwn` and `LateRight` are not used.

## The argument

By `SevenPoorHalf.Stretch.chain` every link has an older one within two epochs, under a level at least `7/6` higher.  From above the levels are bounded by the
rise bound `SevenRiseEven.rise_first`: no follower is ever more than `1/2` above `A`.  Under a link at `Y` another no-caller is on `Y` or on its row, at
most `κ + 1/2` lower, so `Y ≤ A + κ + 1`.  Hence `q` links cost `7/6 q` of height.  Not one follower but the whole team pays: who obeys a signal under `Y`
has all followers of both halves at most on `Y`.  If no such low time comes in four epochs, these epochs are `Clean`, and `right_clean` applies.

With at most three colours the ranks of the two no-callers in `Stretch.older` add up to less than `3`, so both are `1`.

## Computed, not proved here

A random search in exact arithmetic, not exhaustive, 19 CPU-minutes, posted on the task before the proof, `n = 12`, three colours.  *Idle starts*: about
369000 signals, none with a wrong rank.  *Planted old targets* (a run need not reach them), chosen so that a second link is near: about 1526000 signals, 3604
with a wrong rank, 2871 of them links; all in epoch 0, none later.  A second link of a chain was not seen.  *Control*: the same program finds the
homecoming of task 7160, with the other leader on its way, for `n = 6` (421) and `n = 8` (249).

## Not proved here

* Whether a chain can have two links at all, and whether a team can sink without bound while `Seen` and `Inside` hold.
* Item (2) in both cases, exactly one no-caller of rank at least 2 and none; and item (3) without `Clean` and without a bound on the heights.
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

namespace SevenPoorChain

open SevenSpan (plc tgt)
open SevenNoSink (Moves)
open SevenSeenService
open SevenLateSignals (Reads)
open SevenHeldSignals (Field field_of)
open SevenHeldService (AllHeld)
open SevenLateClear (OwnRank)
open SevenOwnRank (AllRight)
open SevenCallerChain (noCallers Rested epoch_times level_le three_noCallers)
open SevenPoorHalf (Stretch Deeper Told Clean stretch_of told_iff right_clean both)

/-! ## Who is told a wrong rank, in numbers -/

section numbers

variable {N : ℕ} {H Q : Finset (Fin N)} {a d ρ κ : Fin N → ℝ} {D : ℝ} {M : ℕ} {Lk : ℕ → Prop} {Sg Ls : ℕ → Fin N → Prop}
  {h z : ℕ → Fin N → ℝ} {p v p' v' : ℕ → ℝ} {μ : ℕ → ℕ} {T : ℕ}

/-- `SevenPoorHalf.Stretch.older_deeper` with the rows: the no-caller `c'` that was told a greater rank before, and one more no-caller `c''`, have
rows that are together less than `D + 1/2` below their level. -/
theorem older_low (S : Stretch H Q a d ρ κ D M Lk Sg Ls h z p v p' v' μ T) {n : ℕ} (hn : n + 2 < M) {k : ℕ} (h1 : μ (n + 3) ≤ k) (kT : k < T)
    {c : Fin N} {Y : ℝ} (B : Deeper H Q a d ρ κ D Sg h z p v k c Y) : ∃ c' ∈ Q, (∃ c'' ∈ Q, c'' ≠ c' ∧ ρ c' + ρ c'' < D + 1 / 2) ∧
      ∃ k' Y', μ (n + 1) ≤ k' ∧ k' < k ∧ Deeper H Q a d ρ κ D Sg h z p v k' c' Y' ∧ Y + 7 / 6 ≤ Y' := by
  have G := S.geo
  have m1 := S.mono 0 (n + 2) (by omega)
  have m2 := S.mono (n + 2) (n + 3) (by omega)
  obtain ⟨-, nk, off, -⟩ := S.sig k c (by omega) kT B.2.1
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev (n + 2) hn k h1 kT.le
  obtain ⟨X, g, σ, σ', V⟩ := S.sight (by omega) i2 kT.le i3 i4 off
  obtain ⟨j, f, Y₀, j1, j2, C, hne, ns⟩ := S.start (by omega) i2 kT i3 i4 V B.2.2.1 (S.other (by omega) i2 kT i3 i4 V B)
  obtain ⟨-, c', hc', -, ⟨c'', hc'', -, q1, q2⟩, k', Y', k1, k2, B', l1, -⟩ := S.older (by omega) i1 j1 (by omega) i3
    (fun u u1 u2 => i4 u u1 (by omega)) V C.circ (f := f) (fun c hc hcf => C.others c (S.sub hc) hcf) (fun c hc _ => ns c hc) hne
  obtain ⟨-, β, b0, b1, o⟩ := S.leg (by omega) i2 kT.le i3 i4 V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  have := (level_le G V.mem y0 y1 o B.2.2.1.circ).2.1
  exact ⟨c', hc', ⟨c'', hc'', q1, q2⟩, k', Y', k1, by omega, B', by linarith⟩

end numbers

/-! ## In a stretch of a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **With at most three colours only no-callers of the first rank carry a chain**: every no-caller that is told a greater rank, four epochs after
the start of the stretch or later, has an older signal of this kind, `7/6` higher, that went to a no-caller of rank 1, and the half has another
no-caller of rank 1. -/
theorem older_first (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 3)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card) {m t : ℕ} (E : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h2 : t < T) {g : Fin w.1.n} {Y : ℝ}
    (hB : Told r α c b b' l l' s t g Y) : ∃ g' t' Y', s ≤ t' ∧ t' < t ∧ Told r α c b b' l l' s t' g' Y' ∧ Y + 7 / 6 ≤ Y' ∧
      rk (palette w.1.col) (w.1.col g') = 1 ∧ ∃ g'' ∈ noCallers r α c b b' l l' s, g'' ≠ g' ∧ rk (palette w.1.col) (w.1.col g'') = 1 := by
  obtain ⟨m₀, E₀, E⟩ := E
  have E : r.EpochsBetween 3 m₀ m := E
  obtain ⟨μ, u1, u2, u3, u4⟩ := epoch_times E
  have S := stretch_of F hO hQ E₀ u1.ge u3 u4 (u2.trans (h1.trans h2.le))
  have a0 := E₀.1
  have a1 := u3 0 1 (by omega)
  have a2 := u3 1 3 (by omega)
  obtain ⟨g', -, ⟨g'', hg'', q1, q2⟩, t', Y', b1, b2, B', b3⟩ :=
    older_low S (n := 0) (by omega) (u2.trans h1) h2 ((told_iff F (by omega) h2).2 hB)
  have b1 : μ 1 ≤ t' := by simpa using b1
  have p1 := rk_pos (mem_palette w.1.col g')
  have p2 := rk_pos (mem_palette w.1.col g'')
  have q3 : rk (palette w.1.col) (w.1.col g') + rk (palette w.1.col) (w.1.col g'') < (palette w.1.col).card := by
    unfold below at q2
    have : (rk (palette w.1.col) (w.1.col g') : ℝ) + rk (palette w.1.col) (w.1.col g'') < (palette w.1.col).card := by linarith
    exact_mod_cast this
  exact ⟨g', t', Y', by omega, b2, (told_iff F (by omega) (by omega)).1 B', b3, by omega, g'', hg'', q1, by omega⟩

/-- **A chain of `q` links**: a no-caller that is told a greater rank `2 q + 2` epochs after `s` under `Y` has an older signal of this kind after `s`
under a level at least `7/6 q` higher. -/
theorem links (F : Field r α c e b b' l l' s T)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card) (q : ℕ) {m t : ℕ} (E : r.EpochsBetween (2 * q + 2) s m) (h1 : m ≤ t) (h2 : t < T)
    {g : Fin w.1.n} {Y : ℝ} (hB : Told r α c b b' l l' s t g Y) : ∃ g' t' Y', s ≤ t' ∧ t' ≤ t ∧ Told r α c b b' l l' s t' g' Y' ∧
      Y + 7 / 6 * q ≤ Y' := by
  obtain ⟨m₀, E₀, E⟩ := E
  have E : r.EpochsBetween (2 * q + 1) m₀ m := E
  obtain ⟨μ, u1, u2, u3, u4⟩ := epoch_times E
  have S := stretch_of F hO hQ E₀ u1.ge u3 u4 (u2.trans (h1.trans h2.le))
  have a0 := E₀.1
  have a1 := u3 0 1 (by omega)
  have a2 := u3 1 (2 * q + 1) (by omega)
  obtain ⟨g', t', Y', b1, b2, B', b3⟩ := S.chain q (n := 0) (by omega) (by simpa using u2.trans h1) h2 ((told_iff F (by omega) h2).2 hB)
  have b1 : μ 1 ≤ t' := by simpa using b1
  exact ⟨g', t', Y', by omega, b2, (told_iff F (by omega) (by omega)).1 B', b3⟩

/-- **While a signal is read under `Y`, no follower of the team is above `Y`.** -/
theorem all_under {t : ℕ} {g : Fin w.1.n} {Y : ℝ} (hB : Told r α c b b' l l' s t g Y) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) : (plc r α c t f).2 ≤ Y := by
  obtain ⟨-, -, ⟨j, R⟩, -⟩ := hB
  by_cases hfg : f = g
  · rw [hfg]; exact R.top
  have r0 : rowOf w.1.col Y f ≤ Y := by
    have : (0 : ℝ) ≤ (rk (palette w.1.col) (w.1.col f) : ℕ) := Nat.cast_nonneg _
    rw [row_at]; unfold below; linarith
  rcases R.other f hf hfg with (h | h) | ⟨-, h, -⟩
  · exact h.le
  · exact h.le.trans r0
  · exact h.le

/-- **The no-callers of a half do not depend on the time.** -/
theorem noCallers_same (F : Field r α c e b b' l l' s T) {s₁ : ℕ} (h1 : s ≤ s₁) (h2 : s₁ ≤ T) :
    noCallers r α c b b' l l' s₁ = noCallers r α c b b' l l' s := by
  have h₀ := F.team le_rfl (h1.trans h2)
  have h := F.team h1 h2
  ext g
  unfold noCallers
  rw [Finset.mem_filter, Finset.mem_filter, same_half h₀ h, mem_half]
  exact and_congr Iff.rfl (and_congr (not_congr ⟨h.same_caller h₀, h₀.same_caller h⟩) (not_congr ⟨h.same_caller h₀, h₀.same_caller h⟩))

/-- `Told` with the no-callers of a later time. -/
theorem told_from (F : Field r α c e b b' l l' s T) {s₁ : ℕ} (h1 : s ≤ s₁) (h2 : s₁ ≤ T) {t : ℕ} {g : Fin w.1.n} {Y : ℝ}
    (hB : Told r α c b b' l l' s₁ t g Y) : Told r α c b b' l l' s t g Y := by
  obtain ⟨q1, ⟨q2, q3⟩, q4⟩ := hB
  exact ⟨noCallers_same F h1 h2 ▸ q1, ⟨(same_half (F.team le_rfl (h1.trans h2)) (F.team h1 h2)).2 (mem_half.1 q2), q3⟩, q4⟩

/-- A `Field` of a stretch is one of every later part. -/
theorem field_later (F : Field r α c e b b' l l' s T) {s₁ : ℕ} (h : s ≤ s₁) : Field r α c e b b' l l' s₁ T :=
  ⟨F.duo, F.n8, fun t a1 a2 => F.near t (h.trans a1) a2, fun t a1 a2 => F.quiet t (h.trans a1) a2, fun t a1 a2 => F.view t (h.trans a1) a2⟩

end runs

/-! ## The heights of a run from a frame -/

section start

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- No follower stands above `A` at the start of the run. -/
def StartsUnder (r : SepERun (axesAt δ) program w.1 w.junk) (α c A : ℝ) : Prop :=
  ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c 0 f).2 ≤ A

/-- **The greatest level of a wrong signal**: in a run from a frame with all followers at most on `A` at the start, a no-caller is told a greater rank
only under a level of at most `A + κ + 1`, for `κ` colours, at any time. -/
theorem level_top (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {A : ℝ} (hA : StartsUnder r α c A) (F : Field r α c e b b' l l' s T)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card) {t : ℕ} (t1 : s ≤ t) (t2 : t ≤ T) {g : Fin w.1.n} {Y : ℝ}
    (hB : Told r α c b b' l l' s t g Y) : Y ≤ A + (palette w.1.col).card + 1 := by
  have ht := F.team t1 t2
  obtain ⟨f, hf, hfg⟩ := Finset.exists_mem_ne (show 1 < (noCallers r α c b b' l l' s).card by omega) g
  obtain ⟨f1, f2⟩ := (same_half (F.team le_rfl (t1.trans t2)) ht).1 (Finset.mem_filter.1 hf).1
  have up := (SevenRiseEven.rise_first hδ hr F.duo.n5 h2 (T := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) (by rwa [start_at hr]) hA
    (Nat.zero_le t) (f := f) fun b hb hw => ht.not_foll ⟨hb, hw⟩ f1).1
  obtain ⟨-, -, ⟨j, R⟩, -⟩ := hB
  have hk : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have h0 : (0 : ℝ) ≤ (rk (palette w.1.col) (w.1.col f) : ℕ) := Nat.cast_nonneg _
  rcases R.half f f1 f2 hfg with h | h
  · linarith
  · rw [row_at] at h
    unfold below at h
    linarith

/-- **How many links a chain can have, item (1)**: in a run from a frame, a no-caller is told a greater rank under `Y`, `2 q + 2` epochs after `s` or
later, only if `Y ≤ A + κ + 1 - 7/6 q`. -/
theorem links_end (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {A : ℝ} (hA : StartsUnder r α c A) (F : Field r α c e b b' l l' s T)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card) (q : ℕ) {m t : ℕ} (E : r.EpochsBetween (2 * q + 2) s m) (t1 : m ≤ t) (t2 : t < T)
    {g : Fin w.1.n} {Y : ℝ} (hB : Told r α c b b' l l' s t g Y) : Y + 7 / 6 * q ≤ A + (palette w.1.col).card + 1 := by
  obtain ⟨g', t', Y', a1, a2, B', a3⟩ := links F hO hQ q E t1 t2 hB
  exact a3.trans (level_top hδ hr h2 hF hA F hQ a1 (by omega) B')

end start

/-! ## In every run -/

/-- All followers of the team are at most on `B` at the time `t`. -/
def Sunk {δ : ℝ} {w : SepWorld} (r : SepERun (axesAt δ) program w.1 w.junk) (α c B : ℝ) (t : ℕ) : Prop :=
  ∀ f, Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≤ B

/-- **Late signals are right and held, or the team has sunk**, without `Clean`: even `n ≥ 12`, any number `κ` of colours, all teams, a run from a
frame with all followers at most on `A` at the start.  For every `q`: from the end `m` of `2 q + 16` epochs on every signal is right and held; or at some
time in the four epochs from `s₁` to `m₁`, which begin `2 q + 2` epochs after `s`, all followers are at most on `A + κ + 1 - 7/6 q`. -/
theorem held_or_sunk {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {A : ℝ} (hA : StartsUnder r α c A) (q : ℕ) {s s₁ m₁ m T : ℕ}
    (E : r.EpochsBetween (2 * q + 2) s s₁) (E₁ : r.EpochsBetween 4 s₁ m₁) (E₂ : r.EpochsBetween 10 m₁ m) (mT : m ≤ T)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧ ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) : (AllHeld r α c m T ∧ AllRight r α c m T) ∨
      ∃ t, s₁ ≤ t ∧ t < m₁ ∧ Sunk r α c (A + (palette w.1.col).card + 1 - 7 / 6 * q) t := by
  by_cases hS : ∃ t, s₁ ≤ t ∧ t < m₁ ∧ Sunk r α c (A + (palette w.1.col).card + 1 - 7 / 6 * q) t
  · exact .inr hS
  left
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have e1 := epochs_le E
  have e2 := epochs_le E₁
  have e3 := epochs_le E₂
  have sT : s ≤ T := by omega
  have key : ∀ {b b' l l'}, Field r α c e b b' l l' s T → ∀ t g Y, s₁ ≤ t → t < m₁ → ¬ Told r α c b b' l l' s₁ t g Y := fun F t g Y a1 a2 hB => by
    have hB := told_from F e1 (by omega) hB
    have := links_end hδ hr h2 hF hA F (fun u g a1 a2 _ => hO u g a1 a2) (three_noCallers F sT hn) q E a1 (by omega) hB
    exact hS ⟨t, a1, a2, fun f hf => (all_under hB hf).trans (by linarith)⟩
  exact both F fun {b b' l l'} F t f h1 h3 hf hw hM hoff => by
    have F' := field_later F e1
    obtain ⟨a1, Ξ, a2, a3⟩ := right_clean F' (fun u g a1 a2 _ => hO u g (e1.trans a1) a2) (three_noCallers F' (by omega) hn) E₁
      (key F) E₂ h1 h3 hf hw hM hoff
    exact ⟨a1, Ξ, a2, a3⟩

/-- **If the team does not sink, late signals are right and held**: at every time from `s` to `T` some follower is above `B`, and
`A + κ + 1 ≤ B + 7/6 q`; then `2 q + 16` epochs are enough.  The number of epochs depends on the start, by `A - B`. -/
theorem held_above {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {A B : ℝ} (hA : StartsUnder r α c A) {q : ℕ}
    (hq : A + (palette w.1.col).card + 1 ≤ B + 7 / 6 * q) {s m T : ℕ} (E : r.EpochsBetween (2 * q + 16) s m) (mT : m ≤ T)
    (hB : ∀ t, s ≤ t → t ≤ T → ¬ Sunk r α c B t)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧ ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) : AllHeld r α c m T ∧ AllRight r α c m T := by
  obtain ⟨s₁, E₀, E⟩ := epochs_add (2 * q + 2) (b := 14) E
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add 4 (b := 10) E
  have e1 := epochs_le E₀
  have e2 := epochs_le E₂
  refine (held_or_sunk hδ hn ho h2 hr hF hA q E₀ E₁ E₂ mT hyp hO).resolve_right fun ⟨t, t1, t2, h⟩ => ?_
  exact hB t (by omega) (by omega) fun f hf => (h f hf).trans (by linarith)

end SevenPoorChain

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
