module

public import MobilityMatters.Survey.Separation.Async.SevenTrueBreaks

@[expose] public section

/-!
# Seventh revision for `separation/async`: `NoClimb` needs three *Looks* of one follower

Hub task 7175.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenTrueBreaks.NoClimb` is neither proved nor refuted here.**  It is proved to be equivalent to `ManyLooks`, its case
in which every follower that is low enough when the leader looks has to make at least three *Looks*.

| source | Lean | status |
|---|---|---|
| ours, on p. 187 (task 7169): while a leader is on its way out and all leaders are exactly on their base columns, a follower stays more than `1/10` below that leader | `SevenTrueBreaks.NoClimb` by `SevenNoClimb.noClimb_iff` | PROVED (CONDITIONAL: `SevenNoClimb.ManyLooks`); by the equivalence it cannot be spared |
| open part: the same, in runs in which every follower whose place and target were more than `3/4` below the leader at some time `s` has made at least three *Looks* that change its target since `s`, while the leader kept its height | `SevenNoClimb.ManyLooks` | PROVED: `manyLooks` (`Async/SevenEvenClimb.lean`, task 7189) |
| ours: a follower with place and target below `h - 3/4` is below `h - 3/4 + k/4` after `k ≤ 2` *Looks* | `SevenNoClimb.climb_run` | PROVED, no hypothesis on the run (uses `SevenTrueBreaks.foll_look`, last clause) |
| ours: hence `Low` while such a follower has made at most two *Looks* | `SevenNoClimb.low_of_climb` | PROVED |
| `TrueBreaks` | `SevenNoClimb.trueBreaks_of_many` | PROVED (CONDITIONAL: `ManyLooks`) |
| helpers: the cells of a run stay (a copy of `SevenReturns.Stay`, `stay_run`, `lead_same`, to keep the import closure at 83) | `SevenNoClimb.Stay`, `stay_run`, `lead_same` | PROVED |
| `PhiDrops` (false), `FirstTargets`, `FewReturns`, `RowOver`, `OverClean` | | not used here |

Heights are in grid units.

## Why

By `SevenTrueBreaks.foll_look` (last clause), the target of a follower at `x` that looks is at most `x + 1/4`, or at most
`h - 3/4`, unless the follower is already at least at `h - 1/4`; here `h` is the height of a leader.  A move goes from the
place to the target, so it keeps every bound that both satisfy.  So a follower with place and target below `h - 3/4` is
below `h - 1/2` after one *Look*, below `h - 1/4` after two, and only a third *Look* can bring it above `h - 1/10`.

## What is left (a flat list)

1. `ManyLooks`, followers with an old target: at the *Look* of the leader a follower is more than `3/4` below it but its
   target (from an earlier *Look*) is not.
2. `ManyLooks`, chains of three or more *Looks*: each of them is a last signal read from rows that must be higher each
   time; the other followers stand on those rows (task 7169, 'What is left').  For even `n` a follower below its row reads
   the colour of the leader of its own half (by hand, not proved).

## Search: evidence, not a proof

The archive search of task 7170 (own C++ program, the literal seventh rule) was steered at `NoClimb`.  It tracks `Since`
for every leader.  Its score is the largest, over the followers, of the smaller distance of place and target below the
leader.  The score is taken only in states where every leader is exactly on its base column and the target is at `2/5` or
beyond and level; `Low` holds iff the score is above `1/10`.  The score is in the archive cells, and low scores are
preferred.  **Doubles with tolerance `10⁻⁷`, not exact arithmetic**: between 0 and 61 comparisons a run fell between
`10⁻¹¹` and `10⁻⁵`.  7 runs of 180 s each (`n = 5, 6, 7` with two and three colours, `n = 8` with two colours; a further
run with `n = 5` and three colours timed out without output), `2·10⁷` steps, `1.3·10⁵` states that meet the premise: **no
violation**.  Least score: `0.764` (`n = 6, 8`, two colours), `0.778` (`n = 6`, three colours), `0.80` (`n = 7`, two
colours), `1.0` (`n = 5`; `n = 7`, three colours).  For odd `n` the premise was met only 290 to 1105 times, so odd `n` is
weakly tested.  **Control**: the same program meets the transient homecoming of task 7160 (55 and 100 times, `n = 6`).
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

namespace SevenNoClimb

open SevenSpan (plc tgt)
open SevenTrueBreaks (Low Since NoClimb)

/-- A point of the segment from `p` to `q` is below every bound that `p` and `q` are below. -/
theorem mix_lt {p q B β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hp : p < B) (hq : q < B) : p + β * (q - p) < B := by
  rcases le_total p q with h | h
  · nlinarith [mul_le_mul_of_nonneg_right b1 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 h)]

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- Place and target of every robot are in the cell that `e` gives it.  The same as `SevenReturns.Stay`, repeated here so
that the import closure stays small. -/
def Stay (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (t : ℕ) : Prop :=
  0 < α ∧ ∀ i, FCol w.1.n (e i) (plc r α c t i).1 ∧ FCol w.1.n (e i) (tgt r α c t i).1

theorem stay_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ}
    (h : Stay r α c e t) (hF : Framed α c (r.posAt (t + 1)) (aimAt r (t + 1))) : Stay r α c e (t + 1) := by
  have hx := (show Framed α c (r.posAt t) (aimAt r t) from ⟨h.1, e, h.2⟩).inj hn
  obtain ⟨hα, e', he'⟩ := hF
  have keep : ∀ j, r.posAt (t + 1) j = r.posAt t j ∨ aimAt r (t + 1) j = aimAt r t j := by
    intro j
    rcases (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with
      ⟨hp, -⟩ | ⟨i, q, -, -, hg⟩ | ⟨i, z, σ, D, β, O, -, hp, -⟩
    · exact .inl (by rw [hp])
    · exact .inr (by rw [hg])
    · exact .inl (by rw [hp])
  refine ⟨hα, fun j => ?_⟩
  have e1 : ((e' j : Fin w.1.n) : ℕ) = e j := by
    rcases keep j with k | k
    · have := (he' j).1
      rw [k] at this
      exact this.index hn (h.2 j).1
    · have := (he' j).2
      rw [k] at this
      exact this.index hn (h.2 j).2
  have := he' j
  rw [e1] at this
  exact this

theorem stay_run (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t))
    {e : Fin w.1.n ≃ Fin w.1.n} {s : ℕ} (h : Stay r α c e s) : ∀ t ≥ s, Stay r α c e t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact stay_succ hr hn ih (hFr (t + 1))

/-- Who leads at one time leads at all times. -/
theorem lead_same (hn : 5 ≤ w.1.n) {b : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {s t : ℕ} (hs : Stay r α c e s)
    (ht : Stay r α c e t) {l : Fin w.1.n} (h : Leads (plc r α c s) b l) : Leads (plc r α c t) b l := by
  obtain ⟨j, -, rfl, hc⟩ := fcol_of_wide hn h.1 h.2
  obtain rfl := hc.index hn (hs.2 l).1
  exact ⟨h.1, ((ht.2 l).1.resolve_right fun h' => h'.1 h.1).2⟩

/-- The number of *Looks* of robot `g` at the times `a, …, t - 1` that change its target. -/
def looks (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (a t : ℕ) : ℕ :=
  ((Finset.Ico a t).filter fun u => tgt r α c (u + 1) g ≠ tgt r α c u g).card

theorem looks_succ (g : Fin w.1.n) {a t : ℕ} (h : a ≤ t) :
    looks r α c g a (t + 1) = looks r α c g a t + if tgt r α c (t + 1) g ≠ tgt r α c t g then 1 else 0 := by
  unfold looks
  rw [Nat.Ico_succ_right_eq_insert_Ico h, Finset.filter_insert]
  split_ifs with hc
  · exact Finset.card_insert_of_notMem fun hm => by simp at hm
  · rfl

theorem looks_self (g : Fin w.1.n) (a : ℕ) : looks r α c g a a = 0 := by
  unfold looks
  rw [Finset.Ico_self, Finset.filter_empty, Finset.card_empty]

/-- **A follower climbs less than `1/4` a *Look***: with place and target below `h - 3/4` at time `a`, while a leader stays
at the height `h` and no break is complete, after `k ≤ 2` *Looks* that change its target both are below
`h - 3/4 + k/4`. -/
theorem climb_run (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {e : Fin w.1.n ≃ Fin w.1.n} {a : ℕ} (hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t)) (hs : Stay r α c e a) {b h : ℝ} {g l : Fin w.1.n}
    (hg : Inner w.1.n (plc r α c a g).1) (hl : Leads (plc r α c a) b l)
    (h0 : (plc r α c a g).2 < h - 3 / 4 ∧ (tgt r α c a g).2 < h - 3 / 4) :
    ∀ t, a ≤ t → (∀ u, a ≤ u → u < t → (plc r α c u l).2 = h ∧ ¬ SevenSpan.Complete r α c u) →
      looks r α c g a t ≤ 2 →
      (plc r α c t g).2 < h - 3 / 4 + (looks r α c g a t : ℝ) / 4 ∧
        (tgt r α c t g).2 < h - 3 / 4 + (looks r α c g a t : ℝ) / 4 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _ _
    rw [looks_self, Nat.cast_zero, zero_div, add_zero]
    exact h0
  | succ t hat ih =>
    intro hH hk
    rw [looks_succ g hat] at hk ⊢
    have hk' : looks r α c g a t ≤ 2 := by split_ifs at hk <;> omega
    obtain ⟨a1, a2⟩ := ih (fun u h1 h3 => hH u h1 (by omega)) hk'
    obtain ⟨hht, hW⟩ := hH t hat (by omega)
    have st := stay_run hr hn hFr hs t hat
    obtain ⟨k, hkd⟩ : ∃ k, k = looks r α c g a t := ⟨_, rfl⟩
    rw [← hkd] at a1 a2 hk hk' ⊢
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rcases SevenTrueBreaks.run_sees hr hn h2 (hFr t) with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, -, hx, hy, hL⟩
    · have : ¬ (tgt r α c (t + 1) g ≠ tgt r α c t g) := by rw [hy]; exact fun h => h rfl
      rw [ite_eq_right this, Nat.add_zero, hx, hy]
      exact ⟨a1, a2⟩
    · have : ¬ (tgt r α c (t + 1) g ≠ tgt r α c t g) := by rw [hy]; exact fun h => h rfl
      rw [ite_eq_right this, Nat.add_zero, hy]
      refine ⟨?_, a2⟩
      rcases eq_or_ne g i with rfl | hgi
      · have e2 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by
          rw [hx]; rfl
        rw [e2]
        exact mix_lt b0 b1 a1 a2
      · rw [hj g hgi]; exact a1
    · rcases eq_or_ne g i with rfl | hgi
      · by_cases hch : tgt r α c (t + 1) g = tgt r α c t g
        · rw [ite_eq_right (not_not.2 hch), Nat.add_zero, hx, hch]
          exact ⟨a1, a2⟩
        · rw [ite_eq_left hch] at hk ⊢
          have k1 : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
          push_cast
          rw [hx]
          refine ⟨by linarith, ?_⟩
          have hi : Inner w.1.n (plc r α c t g).1 :=
            SevenSpan.inner_same (x := plc r α c a) (x' := plc r α c t) hn (fun j => (hs.2 j).1) (fun j => (st.2 j).1) hg
          have hlt : Leads (plc r α c t) b l := lead_same hn hs st hl
          rcases SevenTrueBreaks.foll_look hi hL hW with e1 | ⟨-, -, -, h4⟩
          · rw [e1]; linarith
          · rcases h4 b l hlt with h5 | h5 | h5
            · linarith
            · rw [hht] at h5; linarith
            · rw [hht] at h5; linarith
      · have : ¬ (tgt r α c (t + 1) g ≠ tgt r α c t g) := by rw [hy g hgi]; exact fun h => h rfl
        rw [ite_eq_right this, Nat.add_zero, hx, hy g hgi]
        exact ⟨a1, a2⟩

/-- **`Low` while a low follower has made at most two *Looks*.** -/
theorem low_of_climb (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {e : Fin w.1.n ≃ Fin w.1.n} {a : ℕ} (hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t)) (hs : Stay r α c e a) {b h : ℝ} {g l : Fin w.1.n}
    (hg : Inner w.1.n (plc r α c a g).1) (hl : Leads (plc r α c a) b l)
    (h0 : (plc r α c a g).2 < h - 3 / 4 ∧ (tgt r α c a g).2 < h - 3 / 4) {t : ℕ} (hat : a ≤ t)
    (hH : ∀ u, a ≤ u → u < t → (plc r α c u l).2 = h ∧ ¬ SevenSpan.Complete r α c u)
    (hk : looks r α c g a t ≤ 2) : Low h (plc r α c t) (tgt r α c t) := by
  obtain ⟨a1, a2⟩ := climb_run hr hn h2 hFr hs hg hl h0 t hat hH hk
  have k2 : (looks r α c g a t : ℝ) ≤ 2 := by exact_mod_cast hk
  have st := stay_run hr hn hFr hs t hat
  refine ⟨g, SevenSpan.inner_same (x := plc r α c a) (x' := plc r α c t) hn (fun j => (hs.2 j).1)
    (fun j => (st.2 j).1) hg, by linarith, by linarith⟩

end runs

/-- **The last part**, PROVED (`SevenEvenClimb.manyLooks`): `NoClimb` in the runs in which, for every earlier time `s` since
which the leader kept its
height, every follower whose place and target were then more than `3/4` below the leader has made at least three *Looks*
that change its target. -/
def ManyLooks : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ t, (∀ s ≤ t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s) →
    (∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) →
    ∀ b l, Leads (plc r α c t) b l → 2 / 5 ≤ offs b (tgt r α c t l).1 →
      (tgt r α c t l).2 = (plc r α c t l).2 → Since r α c b l t →
      (∀ s < t, (∀ u, s < u → u ≤ t → (plc r α c u l).2 = (plc r α c s l).2) →
        ∀ g, Inner w.1.n (plc r α c s g).1 → (plc r α c s g).2 < (plc r α c s l).2 - 3 / 4 →
          (tgt r α c s g).2 < (plc r α c s l).2 - 3 / 4 → 3 ≤ looks r α c g s t) →
        Low (plc r α c t l).2 (plc r α c t) (tgt r α c t)

/-- **`NoClimb` is equivalent to its open case `ManyLooks`.** -/
theorem noClimb_iff : NoClimb ↔ ManyLooks := by
  constructor
  · intro hN δ hδ w hn h2 r hr α c hF t hC hb b l hl ho ht hS _
    exact hN δ hδ w hn h2 r hr α c hF t hC hb b l hl ho ht hS
  · intro hM δ hδ w hn h2 r hr α c hF t hC hb b l hl ho ht hS
    by_cases hm : ∀ s < t, (∀ u, s < u → u ≤ t → (plc r α c u l).2 = (plc r α c s l).2) →
        ∀ g, Inner w.1.n (plc r α c s g).1 → (plc r α c s g).2 < (plc r α c s l).2 - 3 / 4 →
          (tgt r α c s g).2 < (plc r α c s l).2 - 3 / 4 → 3 ≤ looks r α c g s t
    · exact hM δ hδ w hn h2 r hr α c hF t hC hb b l hl ho ht hS hm
    push Not at hm
    obtain ⟨s, hst, hH, g, hg, hp, htg, hk⟩ := hm
    have hg0 : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
    have hF0 : Framed α c (r.posAt 0) (aimAt r 0) := by
      rw [start_at hr, hg0]; exact framed_of_vert hn hF fun _ => rfl
    have hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t) := fun t =>
      p2_frame δ hδ w r hr hn h2 α c 0 hF0 t (Nat.zero_le t)
    obtain ⟨hα, e, he⟩ := hF0
    have h0 : Stay r α c e 0 := ⟨hα, he⟩
    have ss := stay_run hr hn hFr h0 s (Nat.zero_le s)
    have stt := stay_run hr hn hFr h0 t (Nat.zero_le t)
    have hls : Leads (plc r α c s) b l := lead_same hn stt ss hl
    rw [hH t hst le_rfl]
    exact low_of_climb hr hn h2 hFr ss hg hls ⟨hp, htg⟩ hst.le (fun u h1 h3 => ⟨by
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · rfl
        · exact hH u h1' h3.le, (hC u (by omega)).2⟩) (by omega)

/-- **`TrueBreaks` from `ManyLooks`.** -/
theorem trueBreaks_of_many (hM : ManyLooks) : SevenSpan.TrueBreaks :=
  SevenTrueBreaks.trueBreaks_of (noClimb_iff.2 hM)

end SevenNoClimb

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
