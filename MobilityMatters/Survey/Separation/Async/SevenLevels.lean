module

public import MobilityMatters.Survey.Separation.Async.SevenLowWide
public import MobilityMatters.Survey.Separation.Async.SevenEvenClimb
public import MobilityMatters.Survey.Separation.Async.SevenSeen

@[expose] public section

/-!
# Seventh revision for `separation/async`: a leader over a low follower of any half, and out for good (even `n`)

Hub task 7219.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenDrift.LowWide` is NOT decided here, neither proved nor refuted.**  Proved is part (a) of the task, for even `n` (end
bases, `b ≠ 0`): what a leader over a low follower does, for a follower of either half, inside the base, on the base column and
outside.  Part (b), a bound on how often the team comes to one level again, and part (c), the margin `√3/6 - 1/4`, are open.

`κ` is the number of colours; heights are in grid units; `offs` is the offset of a leader from its base, negative inside.
A state is `Low` (`SevenLowWide.Low`) if the follower does not rise and is more than `3/4` below the leader and its target.

| source | Lean | status |
|---|---|---|
| the followers' half of `Span`, with free constants | `SevenDrift.LowWide C₁ C₂` | STATED ONLY (there), OPEN for large constants; not used here |
| (a), one *Look*: a leader inside its base or on its base column with a low follower of **any half** gets a target more than `3/4` above that follower, with two exceptions | `SevenLevels.low_any` | PROVED; premises: the cells (`FCol`), `n ≥ 5`, `b ≠ 0`, `offs ≤ 0`; the exceptions are in the conclusion, see below |
| (a), the converse reading: outside the two exceptions, a leader gets a target at most `3/4` above a follower only if it was at most `3/4` above it before | `SevenLevels.level_of_down` | PROVED, the same premises |
| (a), runs: a low state stays, or the leader has gone outside in a low state, or one of three events `Exit` has occurred | `SevenLevels.low_or` | PROVED; premises: `Framed` at time 0, `n ≥ 5`, two colours, `b ≠ 0`, at the first time `Leads`, `Inner`, `Low`, `offs ≤ 0` |
| one *Look* of a leader outside its base | `SevenLevels.out_look` | PROVED; the break not complete, no homecoming |
| (a), after the base column: **a leader that is outside, on its way out, over a low follower is out for good**: until the first clean state or complete break no follower of either half gets a new target, the leader stays outside, and there is no homecoming | `SevenLevels.out_final`, by `Gone.move`, `Gone.turn`, `gone_run` | PROVED; premises: the start is a frame (`IsFrame`), `n ≥ 5`, two colours, `b ≠ 0`; place **and** target of the leader strictly outside |
| so while followers still get new targets, no leader has been in such a state | `SevenLevels.not_out_before` | PROVED, the same premises |
| (b) a bound, independent of the run, on the number of times the team comes to one level again | | NOT PROVED, see the list below |
| (c) the margin `√3/6 - 1/4 = 0.039` of item (3) of `SevenDrift` | | not examined further |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

No open statement is a hypothesis.  `out_final` uses the proved `SevenEvenClimb.noClimb`.

## The exceptions

* `low_any`: (i) the leader is on its base column and all followers are within `1/4` of their rows under one `Ξ` (`Rows`): there
  a call may send it to a row; (ii) the other leader stands on the signal point of this follower, which has not obeyed yet
  (`Signalled`): then the target is at most `1/3` below the leader, but the follower may be only `5/12` below it.
* `Exit`, on runs: a *Look* of the leader in case (i) or (ii), or a new target of the follower above its place; the latter
  needs **all** leaders on their base columns.
* `Exit` says that such an event has occurred, not that the low state is lost by it.

## What this gives for `LowWide`

In an `out_final` state the followers' targets are fixed up to the first clean state or complete break, so nothing drifts
before that time.  So
all new targets of followers that `SevenDrift.turns` asks for lie before the first time a leader is outside over a low follower.
The homecoming of task 7160 (`SevenPhi.bad_run`) is no exception: there the leader outside is `1/10` above the followers.

## By hand, NOT in Lean: why a second round is not expected

Suppose the team is on one level `X`, with no old target below it.  After the first follower is low, a leader inside its base
goes straight down no more.  Then the common `Ξ` cannot rise, since the followers already on their rows would have to rise.
So all followers are served under values that only fall, and to meet on one level again at `X' = Ξ - κ - 1/2` their targets must
all be exactly `X'`: no old target is left below `X'`.  Without such a target no view on the next level is unsound while a
leader is on a ray, so no leader goes down there, and all later ranks are right.  This is a sketch: the order of the last
signals of `±1/4` was gone through for `n = 6` only, and only by hand.

## Search: evidence, not a proof

The program of task 7206 (literal rules, long double, tolerance `10⁻¹¹`, **not exact arithmetic**), changed in three points:
states with a leader outside are kept, except beyond `2/5` and except those that `out_final` proves to be final; homecomings are
events of their own; the start of task 7160 can be given.  About 11 CPU-minutes in all, with a first random walk.

* **Control, task 7160**: from the start of `SevenPhi.bad_run` it finds the transient homecoming, and that search ended by
  itself (1139 states).  **Control, `SevenLowLooks.bad_run`**: a target `3.15` below the start is found (`3.04` was known).
  **Control, task 7191** (`n = 5`, planted old targets `1` below): the whole team gets `2.75` lower in 25 CPU-seconds, more than
  the planted depth and one round of `3/2`; so it finds the start of that drift, but it was not followed further here.
* **Even `n`**, 94 runs of 3 to 10 CPU-seconds.  The depth is that of the highest final place of a follower.
  `n = 6`, two colours, all 14 colourings of the followers with leaders of rank 2: `1.5` from the start of task 7160 (all 14
  ended by themselves), `2.5` from idle leaders `√3/6` inside, `3.5` with planted old targets (`0` to `4` below, not equal for all).
  `n = 6`, three colours, 14 samples: `2.5` from the start of task 7160, `4.45` with planted old targets.  `n = 8`, two colours,
  10 samples: `2.5`.
* In each of the 94 runs this is at most one round of `κ + 1/2` below the deepest planted target.  No second round was seen.
  Limits: 67 of the 94 runs were cut by time; leaders of rank 1 were not tried for `n = 6` with two colours; places beyond `2/5` were dropped.
* The first random walk also finds the homecoming of task 7160, but it does **not** find the drift of task 7191 in 40
  CPU-seconds; its silence for even `n` has no weight.

## What is left (a flat list)

1. `LowWide` for some constants, even `n`: a bound on the number of new targets of one follower before the first complete break
   (`SevenDrift.few_span`).  By `not_out_before` only times before the first `out_final` state count.
2. For it: after the first follower is low, the common `Ξ` does not rise as long as no old target is more than one row deep (the
   sketch above).  The rise of task 7206 needs a far follower with an old target more than one row deep.
3. For it: when the team comes to one level again, no old target is left below that level.  This needs the last signals of
   `±1/4`, with the leaders called in every order.
4. For it: on a level without old targets below it, no leader inside its base sees an unsound view.
5. Item (3) of `SevenDrift`, the margin `√3/6 - 1/4`.
6. The count from the start: idle leaders at any places, and leaders outside at the start (a homecoming).
7. The exception `Signalled`: whether a leader can go down after it while the follower is less than `3/4` below.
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

namespace SevenLevels

open SevenSpan (Look plc tgt)
open SevenTrueBreaks (Range Fine Move)
open SevenOver (HomeX WaitX)
open SevenLowWide (Low offs_sign)
open Settle (Cells le_mix mix_le)

/-! ## One *Look* of a leader with a low follower in any half -/

section look

variable {n m : ℕ} {K : Finset (Fin m)} {S Q : GridView m} {b b' u v Ξ σ β : ℝ} {t : ℝ × ℝ}
variable {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f i l : Fin n} {z : ℝ × ℝ}

/-- **The places of a last phase**, as far as the followers go: under some `Ξ` every follower is within `1/4` of its row. -/
def Rows (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) : Prop :=
  ∃ Ξ, ∀ g, Inner n (x g).1 → |(x g).2 - row Ξ (rk (palette col) (col g))| ≤ 1 / 4

/-- **The other leader signals to `f`**: a leader with another base than `b`, in whose half `f` is, stands exactly on the signal
point under `Ξ` for the column of `f` and a rank `k`, and `f` is above that row and not above `Ξ`. -/
def Signalled (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b : ℝ) (f : Fin n) : Prop :=
  ∃ b' l' Ξ k, b' ≠ b ∧ Leads x b' l' ∧ Own b' (x f).1 ∧ 1 ≤ k ∧ k ≤ (palette col).card ∧
    x l' = sig n (palette col).card b' Ξ (x f).1 k ∧ row Ξ k < (x f).2 ∧ (x f).2 ≤ Ξ

/-- For even `n` every abscissa belongs to one of two different bases. -/
theorem own_or (hb : Base n b) (h0 : b ≠ 0) (hb' : Base n b') (hne : b' ≠ b) (v : ℝ) : Own b v ∨ Own b' v := by
  have ho : ¬ Odd n := fun ho => h0 ((base_odd ho).1 hb)
  have e : b' = -b := by
    rcases (base_even ho).1 hb with h1 | h1 <;> rcases (base_even ho).1 hb' with h2 | h2 <;>
      first | exact absurd (h2.trans h1.symm) hne | linarith
  unfold Own
  rw [e]
  rcases le_total 0 (v * b) with h | h
  · exact .inl h
  · exact .inr (by linarith)

/-- **One *Look* of a leader inside its base or on its base column, with a low follower in any half.**  If the follower `f` is
more than `3/4` below the leader, then `f` is more than `3/4` below the new target too; or the leader is on its base column in a
last phase; or `f` is just being signalled by the other leader, and the target is at most `1/3` below the leader. -/
theorem low_any (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hin : offs b (x l).1 ≤ 0)
    (hf : Inner n (x f).1) (hlow : (x f).2 + 3 / 4 < (x l).2) (hL : Look col x l z) :
    (x f).2 + 3 / 4 < z.2 ∨ ((x l).1 = b ∧ Rows col x) ∨ (Signalled col x b f ∧ (x l).2 - 1 / 3 ≤ z.2) := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hne : f ≠ l := fun h => SevenSpan.not_lead hf (h ▸ hl)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (x f).2 - (x l).2 := ⟨_, rfl⟩
  have hφ0 : φ < -(3 / 4) := by linarith
  suffices H : φ + 3 / 4 < t.2 ∨ ((x l).1 = b ∧ Rows col x) ∨ (Signalled col x b f ∧ -(1 / 3) ≤ t.2) by
    refine H.imp (fun H => ?_) (.imp_right (.imp_right fun H => ?_))
    · show _ < (x l).2 + β * (t.2 + (x l).2 - (x l).2)
      rcases b0.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_lt_mul_of_pos_left H h, mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ -(φ + 3 / 4))]
    · show _ ≤ (x l).2 + β * (t.2 + (x l).2 - (x l).2)
      nlinarith [mul_le_mul_of_nonneg_left H b0]
  have stay : t.2 = 0 → φ + 3 / 4 < t.2 ∨ ((x l).1 = b ∧ Rows col x) ∨ (Signalled col x b f ∧ -(1 / 3) ≤ t.2) :=
    fun h => .inl (by linarith)
  have hm : (lower (x l).2 x f, col f) ∈ Q := hQ.mem hne
  have hmf : Foll n (lower (x l).2 x f).1 := hf.foll
  have hm2 : (lower (x l).2 x f).2 = φ := hφ.symm
  have r1 : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
  have good : ∀ {Ξ}, Good (palette col) Ξ (lower (x l).2 x f, col f) → 0 ≤ Ξ → φ ≤ Ξ - 3 / 2 := fun h h' => by
    unfold Good Right row at h
    simp only [hm2] at h
    rcases h with h | h <;> linarith
  have old : Three.BreakMove σ n Q b (x l).1 t → φ + 3 / 4 < t.2 := by
    rintro ⟨w, -, ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, l', -, ⟨-, -, h⟩, ht⟩ | ⟨-, ⟨h, ht⟩ | ⟨-, ht⟩⟩⟩⟩⟩ <;> rw [ht] <;> simp only <;>
      linarith
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨-, g, -, ht⟩ | ⟨-, ht⟩⟩
  · exfalso
    have h1 := hH.2.1 _ (mem_pts.2 (.inl rfl)) b hl.1 hl.2
    have h2 := hH.1 _ (mem_pts.2 (.inr ⟨_, hm, rfl⟩)) hf
    have h1' : (0 : ℝ) = H + offs b (x l).1 / 4 := h1.2
    have h3 : 0 ≤ offs b (x l).1 := h1.1.1
    have h2' : φ = H := hm2.symm.trans h2
    linarith
  · rcases ht with ⟨hu, -⟩ | ⟨-, rfl⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · exact stay rfl
  rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases ht with ⟨⟨c, hcK, hS⟩, ht⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
  swap
  · -- a view that is not sound: the leader goes out
    have hwφ : w ≤ φ := by rw [← hm2]; exact hw _ (inner_tidy hm hf) hmf
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨h, -⟩⟩⟩
    · linarith
    · linarith
    · exact stay (by rw [ht])
    · exact absurd ⟨by linarith, by linarith⟩ h
  -- a sound view
  have near : ∀ q ∈ Q, ∀ b₁, Base n b₁ → Wide q.1.1 b₁ → Near q.1.1 b₁ := fun q hq b₁ h1 h2 =>
    (hS.1 b₁ h1 q (Finset.mem_insert_of_mem hq) h2).1
  have hT : tidy n Q = Q := tidy_eq near
  have rob : ∀ q ∈ Q, ∃ j, j ≠ l ∧ q = (lower (x l).2 x j, col j) := fun q hq => (hQ q).1 hq
  have hcolr : ∀ j, Foll n (x j).1 → (x j).1 = (e j : ℕ) - half n := fun j hj => by
    rcases hc j with ⟨h1, h2⟩ | ⟨-, h2⟩
    · by_cases hjl : j = l
      · subst hjl; exact absurd (hS.1 _ h1 _ (Finset.mem_insert_self _ _) h2).1 (hj _ h1)
      · exact absurd (near _ (hQ.mem hjl) _ h1 h2) (hj _ h1)
    · exact h2
  have hOn : ∀ q ∈ Q, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hqf => by
    obtain ⟨j, -, rfl⟩ := rob q hq
    exact ⟨e j, (e j).isLt, hcolr j hqf⟩
  have hK : ∀ q ∈ Q, q.2 ∈ palette col := fun q hq => by obtain ⟨j, -, rfl⟩ := rob q hq; exact mem_palette col j
  have hinj : ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → q.1.1 = q'.1.1 → q.1 = q'.1 := fun q hq q' hq' hqf h => by
    obtain ⟨j, -, rfl⟩ := rob q hq
    obtain ⟨j', -, rfl⟩ := rob q' hq'
    have h : (x j).1 = (x j').1 := h
    have a := hcolr j hqf
    have a' := hcolr j' (h ▸ hqf)
    have : ((e j : ℕ) : ℝ) = (e j' : ℕ) := by linarith
    have : j = j' := e.injective (Fin.ext (by exact_mod_cast this))
    subst this; rfl
  -- followers that are near rows in the view are near rows
  have rows : ∀ Ξ, (∀ q ∈ Q, Foll n q.1.1 → |off (palette col) Ξ q| ≤ 1 / 4) → Rows col x := fun Ξ h => by
    refine ⟨Ξ + (x l).2, fun g hg => ?_⟩
    have := h _ (hQ.mem fun h => SevenSpan.not_lead hg (h ▸ hl)) hg.foll
    unfold off row at this
    unfold row
    have e1 : (x g).2 - (Ξ + (x l).2 - ((rk (palette col) (col g) : ℝ) + 1 / 2)) =
        (lower (x l).2 x g).2 - (Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2)) := by
      show _ = (x g).2 - (x l).2 - _; ring
    rw [e1]; exact this
  have bad : (¬ ∃ Ξ, Two.Live n (palette col) Q b' ((x l).1, 0) Ξ) → (¬ ∃ Ξ, OtherLive n (palette col) Q b' Ξ) →
      ∀ Ξ, Servable n (palette col) Q Ξ → φ = Ξ → (∃ Ξ', Reading n (palette col) Q Ξ') ∨ ((x l).1 = b' ∧ Rows col x) := by
    intro n1 n2 Ξ hsv hΞ
    obtain ⟨-, Ξ', hI | ⟨hoff, hlead⟩⟩ := id hS
    · left
      have r0 : (0 : ℝ) ≤ Ξ' := by
        rcases hI.2.2 b' hb' _ (Finset.mem_insert_self _ _) hw' with h | ⟨q, hq, hqf, hqo, ⟨τ, τ0, -, -, a2⟩, -⟩
        · exact (congrArg Prod.snd h).le
        · have hqQ : q ∈ Q := (Finset.mem_insert.1 hq).resolve_left fun h => by
            subst h; exact hqf b' hb' (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').1
          have := (SevenLowWide.sig_circle (Ξ := Ξ') hb' (hOn q hqQ hqf) hqo hqf (rk_pos (hK q hqQ)) (rk_le _ q.2)).2.2
          unfold sigOf at a2
          simp only at a2
          nlinarith
      have hall := fun q hq hqf => hI.2.1 q (Finset.mem_insert_of_mem hq) hqf
      have allgood : ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ' q := fun q hq hqf => by
        refine (hall q hq hqf).resolve_right ?_
        rintro ⟨b₁, hb₁, ho₁, hr, l₁, hl₁, hw₁, he₁⟩
        have b₁0 : b₁ ≠ 0 := fun h => by
          rw [h] at hb₁
          by_cases hodd : Odd n
          · exact h0 ((base_odd hodd).1 hb')
          · rw [base_even hodd] at hb₁ hb'
            rcases hb₁ with h1 | h1 <;> rcases hb' with h2 | h2 <;> exact h0 (by linarith)
        have uniq : ∀ l₂ ∈ insert (((x l).1, (0 : ℝ)), c) Q, Wide l₂.1.1 b₁ → l₂.1 = l₁.1 := by
          have lead : ∀ l₂ ∈ insert (((x l).1, (0 : ℝ)), c) Q, Wide l₂.1.1 b₁ → ∃ j, l₂.1 = lower (x l).2 x j ∧ Leads x b₁ j := by
            intro l₂ h2 h3
            rcases Finset.mem_insert.1 h2 with rfl | h2
            · exact ⟨l, Prod.ext rfl (sub_self _).symm, hb₁, h3⟩
            · obtain ⟨j, -, rfl⟩ := rob l₂ h2
              exact ⟨j, rfl, hb₁, h3⟩
          intro l₂ h2 h3
          obtain ⟨j, e1, a1⟩ := lead l₂ h2 h3
          obtain ⟨j', e2, a2⟩ := lead l₁ hl₁ hw₁
          rw [e1, e2, SevenSpan.lead_one hn hc a1 a2]
        have live := SevenLowWide.descends_live hb₁ b₁0 hOn hK hinj uniq hq hqf ho₁ hr he₁ hall
        rcases Finset.mem_insert.1 hl₁ with rfl | hl₁
        · obtain rfl := wide_unique hn hb₁ hb' hw₁ hw'
          exact n1 ⟨Ξ', live⟩
        · refine n2 ⟨Ξ', b₁, hb₁, fun h => ?_, l₁, hl₁, near l₁ hl₁ b₁ hb₁ hw₁, live⟩
          subst h
          obtain ⟨j, hj, rfl⟩ := rob l₁ hl₁
          exact hj (SevenSpan.lead_one hn hc ⟨hb₁, hw₁⟩ hl)
      refine ⟨Ξ', SevenLowWide.reading_right ⟨_, hm, hmf⟩ fun q hq hqf => ?_⟩
      have a := allgood q hq hqf
      refine a.resolve_left fun a => ?_
      have r2 : (0 : ℝ) ≤ rk (palette col) q.2 := Nat.cast_nonneg _
      have := hsv.1 q hq hqf
      unfold Good Right row at this
      rcases this with h | h <;> linarith
    · by_cases hx : (x l).1 = b'
      · exact .inr ⟨hx, rows Ξ' fun q hq hqf => (hoff q (Finset.mem_insert_of_mem hq) hqf).1⟩
      left
      rcases hlead b' hb' _ (Finset.mem_insert_self _ _) hw' with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, -⟩
      · exact absurd h hx
      · exact absurd (congrArg Prod.fst h) hx
      · exact absurd h hx
      · exact ⟨Ξ', SevenLowWide.reading_right ⟨_, hm, hmf⟩ fun q hq hqf => hall q (Finset.mem_insert_of_mem hq) hqf⟩
  have serve : ∀ {Ξ}, Good (palette col) Ξ (lower (x l).2 x f, col f) → 0 ≤ Ξ →
      SignalStep σ n (palette col) Q b' (x l).1 Ξ t → φ + 3 / 4 < t.2 := fun hg hΞ h => by
    have := good hg hΞ
    rcases SevenLowWide.signalStep_floor h with h | h <;> linarith
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ht⟩ | ⟨n1, ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨n2, ⟨-, Ξ, ⟨hR, -⟩, ht⟩ | ⟨-, ⟨⟨n3, -⟩, Ξ, hG, ht⟩ | ⟨-, ht⟩⟩⟩⟩⟩
  · exact stay (by rw [ht])
  · exact .inl (old ht)
  · rcases ht with ⟨-, Ξ, ⟨hOL, hO⟩, ht⟩ | ⟨-, ht⟩
    · -- service together with the other leader
      by_cases hof : Own b' (x f).1
      · exact .inl (serve (hO.1 _ hm hmf hof) hO.2.1 ht)
      obtain ⟨b₁, hb₁, hne₁, l₁, hl₁, hnr, q, hq, k, ⟨hsig, k1, k2, hqo, hqf, hrest⟩, hr1, hr2⟩ := hOL
      have hof₁ : Own b₁ (x f).1 := (own_or hb' h0 hb₁ hne₁ _).resolve_left hof
      by_cases hqe : lower (x l).2 x f = q.1
      · obtain ⟨j, -, rfl⟩ := rob l₁ hl₁
        refine .inr (.inr ⟨⟨b₁, j, Ξ + (x l).2, k, hne₁, ⟨hb₁, wide_of_near hnr⟩, hof₁, k1, k2, ?_, ?_, ?_⟩, ?_⟩)
        · rw [← hqe] at hsig
          have e1 := congrArg Prod.fst hsig
          have e2 := congrArg Prod.snd hsig
          refine Prod.ext e1 ?_
          have e2 : (x j).2 - (x l).2 = Ξ - Real.sin (ang n (palette col).card b₁ (x f).1 k) / 3 := e2
          show (x j).2 = Ξ + (x l).2 - Real.sin (ang n (palette col).card b₁ (x f).1 k) / 3
          linarith
        · rw [← hqe, hm2] at hr1; unfold row at hr1 ⊢; linarith
        · rw [← hqe, hm2] at hr2; linarith
        · have := hO.2.1
          have : (0 : ℝ) ≤ Ξ := this
          rcases SevenLowWide.signalStep_floor ht with h | h <;> linarith
      · exact .inl (serve (hrest _ hm hmf hof₁ hqe) hO.2.1 ht)
    · exact stay (by rw [ht])
  · by_cases hx : (x l).1 = b'
    · exact .inr (.inl ⟨hx, rows Ξ fun q hq hqf => (hR.1.1.2.1 q hq hqf).1⟩)
    left
    have a := (abs_le.1 (hR.1.1.2.1 _ hm hmf).1).2
    unfold off row at a
    simp only [hm2] at a
    rcases ht with ⟨-, ht⟩ | ⟨h, -⟩
    · rw [ht]; simp only; linarith
    · exact absurd (.inl hx) h
  · have a := hG.1 _ hm hmf
    rcases ht with ⟨hO, ht⟩ | ⟨-, ht⟩
    · rw [Ready, hT] at hO
      exact .inl (serve a hO.1.2.1 ht)
    · unfold Good Right row at a
      simp only [hm2] at a
      rcases a with a | a
      · rcases bad n1 n2 Ξ hG a with h | h
        · exact absurd h n3
        · exact .inr (.inl h)
      · left; rw [ht]; simp only; linarith
  · exact .inl (old ht)

/-- **A leader goes down only from a level.**  If a leader that is not outside gets a target at most `3/4` above the follower `g`,
off a last phase and while `g` is not being signalled by the other leader, then `g` was at most `3/4` below the leader before. -/
theorem level_of_down (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hin : offs b (x l).1 ≤ 0)
    (hL : Look col x l z) (hrow : ¬ ((x l).1 = b ∧ Rows col x)) (hg : Inner n (x f).1) (hs : ¬ Signalled col x b f)
    (hz : z.2 ≤ (x f).2 + 3 / 4) : (x l).2 ≤ (x f).2 + 3 / 4 := by
  by_contra h
  rcases low_any hn hc hl h0 hin hg (not_le.1 h) hL with h | h | h
  · linarith
  · exact hrow h
  · exact hs h.1

/-! ## One *Look* of a leader outside its base -/

/-- **What a leader outside its base does** before the break is complete, if the places are no homecoming: down at `2/5` to the
other leader that waits lower; or it stays; or out; or sideways to `2/5`, deep below all followers; or straight down, and then,
if it is not yet at `2/5`, no follower is more than `3/4` below it. -/
theorem out_look (hn : 5 ≤ n) (hl : Leads x b i) (h0 : b ≠ 0) (ho : 0 < offs b (x i).1)
    (hL : SevenTrueBreaks.Sees col x i z) (hW : ¬ ∃ h, WaitX x h) (hH : ¬ ∃ H, HomeX x H) :
    ∃ t β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) t β ∧
      ((offs b (x i).1 = 2 / 5 ∧ ∃ b' j, b' ≠ b ∧ Leads x b' j ∧ offs b' (x j).1 = 2 / 5 ∧ (x j).2 < (x i).2 ∧
          t = ((x i).1, (x j).2)) ∨
        t = x i ∨ (offs b t.1 = 1 / 2 ∧ t.2 = (x i).2) ∨
        (offs b t.1 = 2 / 5 ∧ t.2 = (x i).2 ∧ ∀ g, Inner n (x g).1 → (x i).2 + 2 * (palette col).card + 2 ≤ (x g).2) ∨
        (offs b (x i).1 ≠ 2 / 5 ∧ t.1 = (x i).1 ∧ t.2 ≤ (x i).2 ∧
          (offs b (x i).1 < 2 / 5 → ∀ g, Inner n (x g).1 → (x i).2 ≤ (x g).2 + 3 / 4))) := by
  obtain ⟨Q, σ, β, s, hσ, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  refine ⟨_, β, b0, b1, rfl, ?_⟩
  have stay : s = ((x i).1, 0) → (s.1, s.2 + (x i).2) = x i := fun h => by
    rw [h]; exact Prod.ext rfl (zero_add _)
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hl.2 (h' b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases hs with ⟨⟨c, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
  · refine absurd ?_ (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').2
    show Outside b' (x i).1
    unfold Outside
    rw [ite_eq_right h0, ← offs_sign h0]; exact ho
  have low : ∀ g, Inner n (x g).1 → w ≤ (x g).2 - (x i).2 := fun g hg =>
    hw _ (inner_tidy (hQ.mem fun h => SevenSpan.not_lead hg (h ▸ hl)) hg) hg.foll
  rcases hB with ⟨a, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho', h3, -⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
    ⟨a, ⟨h4, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ l).1 hlQ
    have h3 : (x j).2 - (x i).2 < 0 := h3
    refine .inl ⟨a, b'', j, hne, ⟨hb'', hw''⟩, ho', by linarith, Prod.ext rfl ?_⟩
    show (x j).2 - (x i).2 + (x i).2 = _; ring
  · exact .inr (.inl (stay rfl))
  · exact .inr (.inr (.inl ⟨SevenReturns.offs_half h0, zero_add _⟩))
  · exact .inr (.inr (.inr (.inl ⟨SevenReturns.offs_out h0 _, zero_add _, fun g hg => by linarith [low g hg]⟩)))
  · exact .inr (.inr (.inl ⟨SevenReturns.offs_half h0, zero_add _⟩))
  · refine .inr (.inr (.inr (.inr ⟨a, rfl, ?_, fun h g hg => ?_⟩)))
    · show w - 2 * _ - 2 + (x i).2 ≤ _; linarith [not_le.1 h5]
    · have : ¬ w + 3 / 4 < 0 := fun h' => h6 ⟨h, h'⟩
      linarith [low g hg, not_lt.1 this]

/-! ## The states of a leader that went out over a low follower -/

/-- **A leader that is out for good**, place `x`, target `y`: (i) outside, with a low follower that does not rise; or (ii) beyond
`2/5`; or (iii) from `2/5` on and below all places and targets of followers; or (iv) both leaders are from `2/5` on. -/
inductive Gone (x y : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop
  | low (f : Fin n) (hf : Inner n (x f).1) (h : 0 < offs b (x l).1) (h1 : 0 < offs b (y l).1) (h2 : Low x y f l)
  | far (h : 2 / 5 < offs b (x l).1) (h1 : 2 / 5 < offs b (y l).1)
  | under (h : 2 / 5 ≤ offs b (x l).1) (h1 : 2 / 5 ≤ offs b (y l).1) (h2 : (y l).2 ≤ (x l).2)
      (h3 : ∀ f, Inner n (x f).1 → (x l).2 < (x f).2 ∧ (x l).2 < (y f).2)
  | both (b' : ℝ) (l' : Fin n) (hne : b' ≠ b) (hl' : Leads x b' l') (h : 2 / 5 ≤ offs b (x l).1) (h1 : 2 / 5 ≤ offs b (y l).1)
      (h2 : 2 / 5 ≤ offs b' (x l').1) (h3 : 2 / 5 ≤ offs b' (y l').1)

variable {y y' x' : Fin n → ℝ × ℝ}

theorem Gone.out (h : Gone x y b l) : 0 < offs b (x l).1 := by
  cases h with
  | low f hf h h1 h2 => exact h
  | far h h1 => linarith
  | under h h1 h2 h3 => linarith
  | both b' l' hne hl' h h1 h2 h3 => linarith

theorem offs_part (h0 : b ≠ 0) (p q : ℝ × ℝ) (β : ℝ) :
    offs b (partWay p q β).1 = offs b p.1 + β * (offs b q.1 - offs b p.1) := SevenReturns.offs_mix h0 _ _ _

theorem lt_part {a : ℝ} {p q : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : a < p) (h' : a < q) : a < p + β * (q - p) := by
  rcases b0.eq_or_lt with e | e
  · rw [← e]; linarith
  · nlinarith [mul_pos e (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le]

/-- For even `n` there are only two leaders. -/
theorem two_leaders (hn : 5 ≤ n) (hc : Cells x e) {b₁ b₂ b₃ : ℝ} {j₁ j₂ j₃ : Fin n} (h0 : b₁ ≠ 0) (h1 : Leads x b₁ j₁)
    (h2 : Leads x b₂ j₂) (h3 : Leads x b₃ j₃) (hne : b₂ ≠ b₁) : (b₃ = b₁ ∧ j₃ = j₁) ∨ (b₃ = b₂ ∧ j₃ = j₂) := by
  have ho : ¬ Odd n := fun ho => h0 ((base_odd ho).1 h1.1)
  have : b₃ = b₁ ∨ b₃ = b₂ := by
    rcases (base_even ho).1 h1.1 with a1 | a1 <;> rcases (base_even ho).1 h2.1 with a2 | a2 <;>
      rcases (base_even ho).1 h3.1 with a3 | a3 <;> first
        | exact .inl (a3.trans a1.symm) | exact .inr (a3.trans a2.symm) | exact absurd (a2.trans a1.symm) hne
  rcases this with rfl | rfl
  · exact .inl ⟨rfl, SevenSpan.lead_one hn hc h3 h1⟩
  · exact .inr ⟨rfl, SevenSpan.lead_one hn hc h3 h2⟩

/-- **Out for good means no homecoming**, while the break is not complete. -/
theorem Gone.no_home (hn : 5 ≤ n) (hc : Cells x e) (h0 : b ≠ 0) (hl : Leads x b l) (h : Gone x y b l)
    (hW : ¬ ∃ h, WaitX x h) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h1, h2, -⟩
  obtain ⟨⟨a0, a1⟩, a2⟩ := h2 b l hl
  cases h with
  | low f hf h h' hL => have := h1 f hf; have := hL.2.1; linarith
  | far h h' => linarith
  | under h h' h3 h4 =>
    obtain ⟨f, hf⟩ := SevenSpan.inner_ex hn hc
    have := h1 f hf; have := (h4 f hf).1; linarith
  | both b' l' hne hl' h h' h3 h4 =>
    obtain ⟨⟨-, c1⟩, c2⟩ := h2 b' l' hl'
    refine hW ⟨H + 1 / 10, fun b₃ j hj => ?_, fun f hf => by rw [h1 f hf]; linarith⟩
    rcases two_leaders hn hc h0 hl hl' hj hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_antisymm a1 h, by rw [a2, le_antisymm a1 h]; ring⟩
    · exact ⟨le_antisymm c1 h3, by rw [c2, le_antisymm c1 h3]; ring⟩

/-- A move keeps it. -/
theorem Gone.move (h0 : b ≠ 0) (M : Move x y x' e i β) (hl : Leads x b l) (h : Gone x y b l) : Gone x' y b l := by
  have key : ∀ {b : ℝ} {j : Fin n} {a : ℝ}, b ≠ 0 → a ≤ offs b (x j).1 → a ≤ offs b (y j).1 → a ≤ offs b (x' j).1 :=
    fun {b j a} h0 h h' => by
      by_cases hj : j = i
      · subst hj; rw [M.own, offs_part h0]; exact le_mix M.b0 M.b1 h h'
      · rw [M.rest j hj]; exact h
  have keyl : ∀ {a : ℝ}, a < offs b (x l).1 → a < offs b (y l).1 → a < offs b (x' l).1 := fun {a} h h' => by
    by_cases hj : l = i
    · subst hj; rw [M.own, offs_part h0]; exact lt_part M.b0 M.b1 h h'
    · rw [M.rest l hj]; exact h
  cases h with
  | low f hf h h1 hL =>
    obtain ⟨a1, a2, a3⟩ := hL
    have down : (y f).2 ≤ (x' f).2 ∧ (x' f).2 ≤ (x f).2 := by
      by_cases hj : f = i
      · subst hj; rw [M.own]
        exact ⟨le_mix M.b0 M.b1 a1 le_rfl, mix_le M.b0 M.b1 le_rfl a1⟩
      · rw [M.rest f hj]; exact ⟨a1, le_rfl⟩
    refine .low f (M.inner' hf) (keyl h h1) h1 ⟨down.1, ?_, by linarith [down.2]⟩
    have : (x f).2 + 3 / 4 < (x' l).2 := M.gt a2 a3
    linarith [down.2]
  | far h h1 => exact .far (keyl h h1) h1
  | under h h1 h2 h3 =>
    have down : (y l).2 ≤ (x' l).2 ∧ (x' l).2 ≤ (x l).2 := by
      by_cases hj : l = i
      · subst hj; rw [M.own]
        exact ⟨le_mix M.b0 M.b1 h2 le_rfl, mix_le M.b0 M.b1 le_rfl h2⟩
      · rw [M.rest l hj]; exact ⟨h2, le_rfl⟩
    refine .under (key h0 h h1) h1 down.1 fun f hf => ?_
    obtain ⟨c1, c2⟩ := h3 f (M.inner hf)
    exact ⟨down.2.trans_lt (M.gt c1 c2), down.2.trans_lt c2⟩
  | both b' l' hne hl' h h1 h2 h3 =>
    have h0' : b' ≠ 0 := fun h' => by
      have hb := hl'.1
      rw [h'] at hb
      by_cases ho : Odd n
      · exact h0 ((base_odd ho).1 hl.1)
      · have hh : (0 : ℝ) = half n := by rcases (base_even ho).1 hb with h | h <;> linarith
        rcases (base_even ho).1 hl.1 with h | h <;> exact h0 (by linarith)
    exact .both b' l' hne (M.lead' hl') (key h0 h h1) h1 (key h0' h2 h3) h3

/-- **A *Look* keeps it**, while the break is not complete. -/
theorem Gone.turn {S : ℝ → Fin n → Prop} (hn : 5 ≤ n) (hc : Cells x e) (h0 : b ≠ 0) (hl : Leads x b l) (h : Gone x y b l)
    (hW : ¬ ∃ h, WaitX x h) (hR : Range (palette col).card x y)
    (hF : ∀ b l, Leads x b l → Fine (palette col).card (S b l) x y b l)
    (hi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : SevenTrueBreaks.Sees col x i (y' i)) :
    Gone x y' b l ∧ ∀ g, Inner n (x g).1 → y' g = y g := by
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hH := h.no_home hn hc h0 hl hW
  have hout : ∃ b l, Leads x b l ∧ Outside b (x l).1 := ⟨b, l, hl, by
    unfold Outside; rw [ite_eq_right h0, ← offs_sign h0]; exact h.out⟩
  have fo : ∀ g, Inner n (x g).1 → y' g = y g := fun g hg => by
    by_cases hj : g = i
    · subst hj
      rcases SevenSeen.outside_foll hg hL hout with h | ⟨h, h', -⟩
      · rw [h, hi]
      · exact absurd ⟨h, h'⟩ hW
    · exact hy g hj
  refine ⟨?_, fo⟩
  by_cases hli : l = i
  swap
  · -- another robot looks
    have el := hy l hli
    cases h with
    | low f hf h h1 hL' =>
      refine .low f hf h (by rw [el]; exact h1) ?_
      unfold SevenLowWide.Low; rw [fo f hf, el]; exact hL'
    | far h h1 => exact .far h (by rw [el]; exact h1)
    | under h h1 h2 h3 =>
      exact .under h (by rw [el]; exact h1) (by rw [el]; exact h2) fun f hf => by rw [fo f hf]; exact h3 f hf
    | both b' l' hne hl' h h1 h2 h3 =>
      refine .both b' l' hne hl' h (by rw [el]; exact h1) h2 ?_
      by_cases hj : l' = i
      swap
      · rw [hy l' hj]; exact h3
      subst hj
      have h0' : b' ≠ 0 := fun h' => by
        rw [h'] at h2
        have hb := hl'.1
        rw [h'] at hb
        by_cases ho : Odd n
        · exact h0 ((base_odd ho).1 hl.1)
        · have hh : (0 : ℝ) = half n := by rcases (base_even ho).1 hb with h | h <;> linarith
          rcases (base_even ho).1 hl.1 with h | h <;> exact h0 (by linarith)
      obtain ⟨t, β, b0, b1, ez, ht⟩ := out_look hn hl' h0' (by linarith) hL hW hH
      rw [ez, offs_part h0']
      refine le_mix b0 b1 h2 ?_
      rcases ht with ⟨a, -, -, -, -, -, -, rfl⟩ | rfl | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a, -⟩
      · exact h2
      · exact h2
      · rw [a]; norm_num
      · rw [a]
      · rw [a]; exact h2
  subst hli
  obtain ⟨t, β, b0, b1, ez, ht⟩ := out_look hn hl h0 h.out hL hW hH
  have z1 : offs b (y' l).1 = offs b (x l).1 + β * (offs b t.1 - offs b (x l).1) := by rw [ez, offs_part h0]
  have z2 : (y' l).2 = (x l).2 + β * (t.2 - (x l).2) := by rw [ez]; rfl
  cases h with
  | low f hf h h1 hL' =>
    obtain ⟨a1, a2, -⟩ := hL'
    have same : 0 < offs b t.1 → t.2 = (x l).2 → Gone x y' b l := fun h3 h4 =>
      .low f hf h (by rw [z1]; exact lt_part b0 b1 h h3) ⟨by rw [fo f hf]; exact a1, a2, by rw [z2, h4]; linarith⟩
    rcases ht with ⟨a, b', j, hne, hj, ho, hjl, rfl⟩ | rfl | ⟨a, a'⟩ | ⟨a, a', a3⟩ | ⟨a, a', a3, a4⟩
    · -- down at `2/5` to the other leader: that one is not on its way home
      have hjne : j ≠ l := fun h => by rw [h] at hjl; exact lt_irrefl _ hjl
      refine .both b' j hne hj a.ge (by rw [z1]; simp only; rw [a]; linarith) ho.ge ?_
      rw [hy j hjne]
      cases hF b' j hj with
      | wait h h1 h2 h3 h4 => rw [h1, ho]
      | down h h1 h2 h3 => rw [h1, ho]
      | out h hs h1 h2 h3 => exact h1
      | home h hs h1 h3 =>
        exfalso
        obtain ⟨b₃, j₃, hj₃, k1, -⟩ := h3
        rcases two_leaders hn hc h0 hl hj hj₃ hne with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith
      | above h hs h1 h2 h3 => exact h1
      | near h h1 => exact absurd ho h.ne
      | far h hs h1 => exact absurd ho h.ne'
      | way h hs h1 h2 h3 h4 => exact absurd ho h.ne
      | deep h hs h1 h2 h3 => exact absurd ho h
    · exact same h rfl
    · exact same (by rw [a]; norm_num) a'
    · exfalso; have := a3 f hf; linarith
    · have : 2 / 5 < offs b (x l).1 := by
        rcases lt_trichotomy (offs b (x l).1) (2 / 5) with h3 | h3 | h3
        · have := a4 h3 f hf; linarith
        · exact absurd h3 a
        · exact h3
      exact .far this (by rw [z1, a']; linarith)
  | far h h1 =>
    rcases ht with ⟨a, -⟩ | rfl | ⟨a, a'⟩ | ⟨a, a', a3⟩ | ⟨a, a', a3, a4⟩
    · exact absurd a h.ne'
    · exact .far h (by rw [z1]; linarith)
    · exact .far h (by rw [z1]; exact lt_part b0 b1 h (by rw [a]; norm_num))
    · refine .under h.le (by rw [z1]; exact le_mix b0 b1 h.le a.ge) (by rw [z2, a']; linarith) fun f hf => ?_
      have k1 := a3 f hf
      have k2 := (hR f hf).1
      rw [fo f hf]
      constructor <;> linarith
    · exact .far h (by rw [z1, a']; linarith)
  | under h h1 h2 h3 =>
    have dn : t.2 ≤ (x l).2 → 2 / 5 ≤ offs b t.1 → Gone x y' b l := fun k1 k2 =>
      .under h (by rw [z1]; exact le_mix b0 b1 h k2) (by rw [z2]; exact mix_le b0 b1 le_rfl k1)
        fun f hf => by rw [fo f hf]; exact h3 f hf
    rcases ht with ⟨a, b', j, hne, hj, ho, hjl, rfl⟩ | rfl | ⟨a, a'⟩ | ⟨a, a', a3⟩ | ⟨a, a', a3, a4⟩
    · exact dn hjl.le h
    · exact dn le_rfl h
    · exact dn a'.le (by rw [a]; norm_num)
    · exact dn a'.le a.ge
    · exact dn a3 (by rw [a']; exact h)
  | both b' l' hne hl' h h1 h2 h3 =>
    have hjne : l' ≠ l := fun h => by
      subst h
      exact hne (wide_unique hn hl'.1 hl.1 hl'.2 hl.2)
    refine .both b' l' hne hl' h ?_ h2 (by rw [hy l' hjne]; exact h3)
    rw [z1]
    refine le_mix b0 b1 h ?_
    rcases ht with ⟨-, -, -, -, -, -, -, rfl⟩ | rfl | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a, -⟩
    · exact h
    · exact h
    · rw [a]; norm_num
    · rw [a]
    · rw [a]; exact h

end look

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- Up to time `t` no state is clean and no break is complete. -/
def Before (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s

theorem framed_run (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) : Framed α c (r.posAt 0) (aimAt r 0) :=
  (SevenFirstTargets.start_framed hr hn hF).1

/-- **Who is out for good stays out, and no follower gets a new target**, up to the first clean state or complete break. -/
theorem gone_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {b : ℝ} (h0 : b ≠ 0) {l : Fin w.1.n} {s : ℕ}
    (hl : Leads (plc r α c s) b l) (h : Gone (plc r α c s) (tgt r α c s) b l) :
    ∀ t ≥ s, Before r α c t → Gone (plc r α c t) (tgt r α c t) b l ∧
      ∀ g, Inner w.1.n (plc r α c s g).1 → tgt r α c t g = tgt r α c s g := by
  have hF0 := framed_run hr hn hF
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF0
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨h, fun _ _ => rfl⟩
  | succ t ht ih =>
    intro hB
    obtain ⟨i1, i2⟩ := ih fun u hu => hB u (by omega)
    have hl' := SevenSpan.lead_same hn (he s) (he t) hl
    obtain ⟨hFi, hR⟩ := SevenTrueBreaks.fine_run SevenEvenClimb.noClimb hδ hn h2 hr hF t
      (fun u hu => (hB u (by omega)).1) (fun u hu => (hB u (by omega)).2)
    have hW : ¬ ∃ h, WaitX (plc r α c t) h := fun h => (hB t (by omega)).2 (SevenSeen.wait_iff.2 h)
    rcases SevenTrueBreaks.run_sees hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF0 t t.zero_le) with
      ⟨hx, hy⟩ | ⟨i, β, b0, b1, hi, hj, hy⟩ | ⟨i, hi, hx, hj, hL⟩
    · rw [hx, hy]; exact ⟨i1, i2⟩
    · rw [hy]
      exact ⟨i1.move h0 ⟨hn, he t, he (t + 1), b0, b1, hi, hj⟩ hl', i2⟩
    · rw [hx]
      obtain ⟨j1, j2⟩ := i1.turn (S := fun b l => SevenTrueBreaks.Since r α c b l t) hn (he t) h0 hl' hW hR hFi hi hj hL
      exact ⟨j1, fun g hg => (j2 g (SevenSpan.inner_same hn (he s) (he t) hg)).trans (i2 g hg)⟩

/-- **Out over a low follower is out for good.**  Even `n`.  If at time `s` a leader has place and target strictly outside its
base, and some follower that does not rise is more than `3/4` below both, then until the first clean state or complete break
no follower of either half gets a new target, the leader stays outside, and there is no homecoming. -/
theorem out_final (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {b : ℝ} (h0 : b ≠ 0) {f l : Fin w.1.n} {s : ℕ}
    (hl : Leads (plc r α c s) b l) (hf : Inner w.1.n (plc r α c s f).1) (ho : 0 < offs b (plc r α c s l).1)
    (ho' : 0 < offs b (tgt r α c s l).1) (h : Low (plc r α c s) (tgt r α c s) f l) :
    ∀ t ≥ s, Before r α c t → (∀ g, Inner w.1.n (plc r α c s g).1 → tgt r α c t g = tgt r α c s g) ∧
      0 < offs b (plc r α c t l).1 ∧ (¬ SevenSpan.Complete r α c t → ¬ ∃ H, HomeX (plc r α c t) H) := by
  intro t ht hB
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 (framed_run hr hn hF)
  obtain ⟨h1, h3⟩ := gone_run hδ hr hn h2 hF h0 hl (.low f hf ho ho' h) t ht hB
  exact ⟨h3, h1.out, fun hC => h1.no_home hn (he t) h0 (SevenSpan.lead_same hn (he s) (he t) hl)
    fun h => hC (SevenSeen.wait_iff.2 h)⟩

/-- **While followers still get new targets, no leader has gone out over a low follower.**  Even `n`. -/
theorem not_out_before (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {b : ℝ} (h0 : b ≠ 0) {g f l : Fin w.1.n} {s t : ℕ} (hst : s ≤ t)
    (hB : Before r α c (t + 1)) (hg : Inner w.1.n (plc r α c s g).1) (hnew : tgt r α c (t + 1) g ≠ tgt r α c t g)
    (hl : Leads (plc r α c s) b l) (hf : Inner w.1.n (plc r α c s f).1) (ho : 0 < offs b (plc r α c s l).1)
    (ho' : 0 < offs b (tgt r α c s l).1) : ¬ Low (plc r α c s) (tgt r α c s) f l := fun h => by
  have a := (out_final hδ hr hn h2 hF h0 hl hf ho ho' h (t + 1) (by omega) hB).1 g hg
  have b' := (out_final hδ hr hn h2 hF h0 hl hf ho ho' h t hst fun u hu => hB u (by omega)).1 g hg
  exact hnew (a.trans b'.symm)

/-- **The events that can end a low state** of the leader `l` over the follower `f`, at time `u`: a *Look* of `l` on its base
column in a last phase; a *Look* of `l` while the other leader signals to `f`; or a new target of `f` above it, with all
leaders on their base columns. -/
def Exit (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (f l : Fin w.1.n) (u : ℕ) : Prop :=
  (tgt r α c u l = plc r α c u l ∧ (((plc r α c u l).1 = b ∧ Rows w.1.col (plc r α c u)) ∨ Signalled w.1.col (plc r α c u) b f)) ∨
  ((∀ b' l', Leads (plc r α c u) b' l' → (plc r α c u l').1 = b') ∧ (plc r α c u f).2 < (tgt r α c (u + 1) f).2)

/-- **A leader over a low follower in any half**, on runs, even `n`, also on the base column.  From a low state with the leader
not outside, at every later time: the low state still holds and the leader is not outside; or it has gone outside in a low state
(then `out_final` applies); or one of the three events `Exit` has occurred. -/
theorem low_or (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {b : ℝ} (h0 : b ≠ 0) {f l : Fin w.1.n} {s : ℕ}
    (hl : Leads (plc r α c s) b l) (hf : Inner w.1.n (plc r α c s f).1) (hin : offs b (plc r α c s l).1 ≤ 0)
    (h : Low (plc r α c s) (tgt r α c s) f l) :
    ∀ t ≥ s, (Low (plc r α c t) (tgt r α c t) f l ∧ offs b (plc r α c t l).1 ≤ 0) ∨
      (∃ u, s ≤ u ∧ u ≤ t ∧ 0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧
        Low (plc r α c u) (tgt r α c u) f l) ∨
      ∃ u, s ≤ u ∧ u < t ∧ Exit r α c b f l u := by
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact .inl ⟨h, hin⟩
  | succ t ht ih =>
    rcases ih with ⟨⟨i1, i2, i3⟩, hin'⟩ | ⟨u, u1, u2, u3⟩ | ⟨u, u1, u2, u3⟩
    rotate_left
    · exact .inr (.inl ⟨u, u1, by omega, u3⟩)
    · exact .inr (.inr ⟨u, u1, by omega, u3⟩)
    have hl' := SevenSpan.lead_same hn (he s) (he t) hl
    have hf' := SevenSpan.inner_same hn (he s) (he t) hf
    have hne : f ≠ l := fun h' => SevenSpan.not_lead hf' (h' ▸ hl')
    rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
      ⟨hx, hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx, hj, hL⟩
    · rw [hx, hy]; exact .inl ⟨⟨i1, i2, i3⟩, hin'⟩
    · -- a move
      have bet : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [hi]; rfl
      have low : Low (plc r α c (t + 1)) (tgt r α c (t + 1)) f l := by
        rw [hy]
        by_cases h1 : i = f
        · subst h1
          unfold SevenLowWide.Low
          rw [bet, hj l hne.symm]
          have a1 := le_mix β0 β1 i1 le_rfl
          have a2 := mix_le β0 β1 le_rfl i1
          exact ⟨a1, by linarith, by linarith⟩
        · unfold SevenLowWide.Low
          rw [hj f (Ne.symm h1)]
          refine ⟨i1, ?_, i3⟩
          by_cases h3 : i = l
          · subst h3; rw [bet]; exact lt_part β0 β1 i2 i3
          · rw [hj l (Ne.symm h3)]; exact i2
      by_cases ho : offs b (plc r α c (t + 1) l).1 ≤ 0
      · exact .inl ⟨low, ho⟩
      refine .inr (.inl ⟨t + 1, by omega, le_rfl, not_le.1 ho, ?_, low⟩)
      rw [hy]
      by_contra hno
      refine ho ?_
      by_cases h3 : l = i
      · subst h3; rw [hi, offs_part h0]; exact mix_le β0 β1 hin' (not_lt.1 hno)
      · rw [hj l h3]; exact hin'
    · -- a *Look*
      by_cases h1 : i = f
      · subst h1
        have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun ⟨h, hW, _⟩ => by
          have := (hW _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hl'.1 hl'.2).1
          linarith
        by_cases hup : (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2
        · left
          unfold SevenLowWide.Low
          rw [hx, hj l hne.symm]
          exact ⟨⟨hup, i2, i3⟩, hin'⟩
        · refine .inr (.inr ⟨t, ht, t.lt_succ_self, .inr ⟨?_, not_le.1 hup⟩⟩)
          rcases SevenFirstTargets.follower_look hn (he t) hf' hL hW with hz | ⟨-, -, -, -, -, -, -, -, hz⟩ | ⟨hz, -⟩
          · exact absurd (by rw [hz]) hup
          · exact absurd hz hup
          · exact hz
      · by_cases h3 : i = l
        · subst h3
          have low : (plc r α c t f).2 + 3 / 4 < (tgt r α c (t + 1) i).2 →
              Low (plc r α c (t + 1)) (tgt r α c (t + 1)) f i ∧ offs b (plc r α c (t + 1) i).1 ≤ 0 := fun h => by
            unfold SevenLowWide.Low
            rw [hx, hj f (Ne.symm h1)]
            exact ⟨⟨i1, i2, h⟩, hin'⟩
          rcases low_any hn (he t) hl' h0 hin' hf' i2 hL with h | h | h
          · exact .inl (low h)
          · exact .inr (.inr ⟨t, ht, t.lt_succ_self, .inl ⟨hi, .inl h⟩⟩)
          · exact .inr (.inr ⟨t, ht, t.lt_succ_self, .inl ⟨hi, .inr h.1⟩⟩)
        · left
          unfold SevenLowWide.Low
          rw [hx, hj f (Ne.symm h1), hj l (Ne.symm h3)]
          exact ⟨⟨i1, i2, i3⟩, hin'⟩

end runs

end SevenLevels

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
