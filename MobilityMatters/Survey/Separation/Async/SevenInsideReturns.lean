module

public import MobilityMatters.Survey.Separation.Async.SevenCalls

@[expose] public section

/-!
# Seventh revision for `separation/async`: slow returns when for a short time no leader is outside

Hub task 7205.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SpacedReturns` and `SlowReturns` are neither proved nor refuted here.**  `Async/SevenCalls.lean` (task 7197) needs a leader
outside up to one epoch *after* the good view.  Here a leader outside is needed only for the four epochs *before* it; after
the good view both leaders may be on their bases or inside, and one of them may serve its half.  This is the case
'windows that touch "nobody outside" for less than an epoch', item (2) of the task.

| source | Lean | status |
|---|---|---|
| ours, S3 repaired, on pp. 187-189 | `SevenSlowReturns.SpacedReturns`, `SevenSlowReturns.SlowReturns` | STATED ONLY, **OPEN** |
| ours: four epochs with a leader outside, then a good view: from one epoch later on no view is good, whoever is outside | `SevenInsideReturns.last_good` | PROVED; hypotheses: even `n`, `HalfHues` for both bases, no complete break since the good view |
| ours: so before the good view of a slow return that is not the last one, in any four epochs there is a time with nobody outside | `SevenInsideReturns.touch` | PROVED, the same hypotheses |
| ours: one half of the row with its leader below the home line is never sound | `SevenInsideReturns.half_unsound` | PROVED, end bases |
| ours: the followers of the half of a leader that stands on its base column, or outside, stay on the row | `SevenInsideReturns.half_stay` | PROVED, even `n`, `HalfHues`, break not complete |
| ours: this state of one half lasts | `SevenInsideReturns.half_next` | PROVED, even `n`, `HalfHues`, break not complete |

**Hypotheses.**  Besides those in the table, `last_good` and `touch` ask for: `0 < δ`, an admitted run, `5 ≤ n`, two colours,
the frame of the start (`IsFrame`), and that the start is not over up to the good view (`Over`; in `touch` this is part of
`Slow`); `last_good` also that the later time is at least one epoch after the good view, `touch` that `1 ≤ E`.  No open statement is used: not `Span`, `FewReturns`, `PhiDrops`, `RowOver`, `StartLength`, `StartEnds`.
`HalfHues`: in the half of the base, whichever robot is left out, two other followers have different colours.  This is stronger
than `SevenCalls.Hues`, which asks it of all followers together: for `n = 6` it never holds, so `last_good` and `touch` say
nothing there; for `n = 8` the three followers of a half need three colours; with two colours in a half, `n ≥ 10`.  Even `n`,
`HalfHues` and 'no complete break' are gaps of our proof, not restrictions of the paper.

## Why

1. After four epochs with a leader outside no follower moves (`SevenCalls.Even.quiet`).  A good view is then a homecoming to a
   row `ρ`, and, the start not being over, some leader `j` has a pending break: down or out, off the home line
   (`SevenCalls.home_or_pend`).
2. Until `j` moves it is on its base column on the row, or outside.  So its followers get no signal: they obey only the leader
   of their own half, and a signal point is never on the base column.  They read no last signal either: two colours of one
   height are not in one pattern.  What the other leader and its half do is of no importance.
3. When `j` has moved it is below the home line, and its half still rests on `ρ`.  Then no view is sound or a homecoming, for
   any places of the other half.  So `j` only breaks, down or out, its followers stay, and this lasts.
4. The only rule that can end this state is the one for a complete break, which sends followers `1/10` below the leaders.

The hand argument in the list of `SevenCalls.lean`, item 1, is so replaced by a proof, up to complete breaks.

**No search was run for this file**; the search of task 7197 (doubles, tolerance `10⁻⁷`, not exact) is evidence only.

## What is left (a flat list)

1. (Done since, task 7212, `SevenBreakReturns.lean`: this does not occur.)  Even `n`: a complete break after the good view,
   before the next return.
2. Even `n`: both leaders inside or on their bases again and again, so that no four epochs before a good view have a leader
   outside at every time (item (1) of the task; the runs on the rays of task 7162 are of this kind).  By `touch` all slow
   returns but the last are of this kind, up to complete breaks.
3. A half whose followers have one colour, or all but one: `HalfHues` fails (item (3) of the task).
4. Odd `n`.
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

namespace SevenInsideReturns

open Settle (Cells le_mix mix_le)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Toward)
open SevenReturns (offs_mix offs_out offs_half)
open SevenSpacedReturns (Far)
open SevenCalls (Low Pend view_all)

/-! ## One half of the row -/

section grid

variable {n m : ℕ} {x y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ q b ρ : ℝ} {i j : Fin n}
  {Q : GridView m} {s : ℝ × ℝ}

/-- **Two hues remain in the half of `b`**: whoever is left out, two of its other followers have different colours. -/
def HalfHues (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b : ℝ) : Prop :=
  ∀ i, ∃ g g', (g ≠ i ∧ g' ≠ i) ∧ ((Inner n (x g).1 ∧ Own b (x g).1) ∧ Inner n (x g').1 ∧ Own b (x g').1) ∧ col g ≠ col g'

/-- Two colours have no common height in one pattern. -/
theorem half_apart {K : Finset (Fin m)} {a a' : Fin m} (ha : a ∈ K) (ha' : a' ∈ K) (hne : a ≠ a') {h Ξ : ℝ}
    (h1 : |h - (Ξ - ((rk K a : ℝ) + 1 / 2))| ≤ 1 / 4) (h2 : |h - (Ξ - ((rk K a' : ℝ) + 1 / 2))| ≤ 1 / 4) : False := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨d1, d2⟩ := abs_le.1 h2
  rcases lt_or_gt_of_ne (fun e => hne (rk_inj ha ha' e)) with hlt | hlt
  · have : (rk K a : ℝ) + 1 ≤ rk K a' := by exact_mod_cast hlt
    linarith
  · have : (rk K a' : ℝ) + 1 ≤ rk K a := by exact_mod_cast hlt
    linarith

/-- **Places in which one half rests on the row `ρ` and its leader `j` is below the home line are not sound**, whatever the
other half does and whatever the colours of the other robots are.  Heights are measured from `v`. -/
theorem half_unsound (hn : 5 ≤ n) (hc : Cells x e) (hb : b ≠ 0) (hρ : ∀ f, Inner n (x f).1 → Own b (x f).1 → (x f).2 = ρ)
    (hl : Leads x b j) (hlow : Low x y b j ρ) {v : ℝ} {K : Finset (Fin m)} {hue : Fin n → Fin m} {g g' : Fin n}
    (hg : Inner n (x g).1 ∧ Own b (x g).1) (hg' : Inner n (x g').1 ∧ Own b (x g').1) (hK : ∀ i, hue i ∈ K)
    (hne : hue g ≠ hue g') {S : GridView m} (hS : ∀ q, q ∈ S ↔ ∃ i, q = (((x i).1, (x i).2 - v), hue i)) : ¬ Sound n K S := by
  intro hSd
  have mem : ∀ i, (((x i).1, (x i).2 - v), hue i) ∈ S := fun i => (hS _).2 ⟨i, rfl⟩
  obtain ⟨o, h, ⟨o1, -⟩, h1, ⟨h2, h3⟩, -⟩ := hlow
  have hout : ¬ 0 < offs b (x j).1 := fun h => (hSd.1 b hl.1 _ (mem j) hl.2).2 (SevenStretch.outside_of_offs hb h)
  have h0 : offs b (x j).1 = 0 := le_antisymm (not_lt.1 hout) (o1.trans h2)
  have hj2 : (x j).2 < ρ := by linarith
  have hjb : (x j).1 = b := SevenOver.offs_zero h0
  obtain ⟨hnear, Ξ, ⟨-, hf, hr⟩ | ⟨hf, -⟩⟩ := hSd
  · have hΞ : ρ - v ≤ Ξ := by
      have e1 : (x g).2 - v = ρ - v := by rw [hρ g hg.1 hg.2]
      rcases hf _ (mem g) hg.1.foll with (h | h) | ⟨-, -, -, ⟨-, h⟩, -⟩
      · change (x g).2 - v = Ξ at h; linarith
      · change (x g).2 - v = Ξ - ((rk K (hue g) : ℝ) + 1 / 2) at h
        have : (0 : ℝ) ≤ rk K (hue g) := Nat.cast_nonneg _
        linarith
      · change (x g).2 - v < Ξ at h; linarith
    have hj : (x j).2 - v = Ξ := by
      rcases hr b hl.1 _ (mem j) hl.2 with h | ⟨q, hq, q1, q2, ⟨s, -, -, s1, s2⟩, -⟩
      · exact congrArg Prod.snd h
      · obtain ⟨f, rfl⟩ := (hS q).1 hq
        change (x j).1 - b = s * ((sigOf n K b Ξ _).1 - b) at s1
        change (x j).2 - v - Ξ = s * _ at s2
        have hfi : Inner n (x f).1 := (Settle.inner_or hn hc f).resolve_right fun ⟨b', hb'⟩ =>
          q1 b' hb'.1 (hnear b' hb'.1 _ (mem f) hb'.2).1
        have hoff := SevenMixed.sig_off (Ξ := Ξ) hl.1 ⟨(e f : ℕ), (e f).isLt, Settle.inner_at hn hc hfi⟩ q2 q1
          (rk_pos (hK f)) (rk_le K (hue f))
        rw [hjb, sub_self] at s1
        rcases mul_eq_zero.1 s1.symm with h | h
        · rw [h, zero_mul] at s2; linarith
        · exact absurd (sub_eq_zero.1 h) hoff
    linarith
  · have near : ∀ f, Inner n (x f).1 ∧ Own b (x f).1 → |ρ - v - (Ξ - ((rk K (hue f) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun f hf' => by
      have := (hf _ (mem f) hf'.1.foll).1
      change |(x f).2 - v - (Ξ - ((rk K (hue f) : ℝ) + 1 / 2))| ≤ 1 / 4 at this
      rwa [hρ f hf'.1 hf'.2] at this
    exact half_apart (hK g) (hK g') hne (near g hg) (near g' hg')

/-- For even `n` a follower is in one half only. -/
theorem half_one (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hi : Inner n (x i).1) {b' : ℝ} (hb : Base n b) (hb' : Base n b')
    (h : Own b (x i).1) (h' : Own b' (x i).1) : b' = b := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hu : (x i).1 ≠ 0 := fun h0 => hodd (by
    have a := Settle.inner_at hn hc hi
    rw [h0, hh] at a
    have a' : ((n : ℕ) : ℝ) = ((2 * (e i : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨(e i : ℕ), by exact_mod_cast a'⟩)
  have k : b = -b' → False := fun e' => by
    have h1 : 0 ≤ (x i).1 * b := h
    have h2 : 0 ≤ (x i).1 * b' := h'
    rw [e'] at h1
    have h3 : (x i).1 * b' = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hu h4
    · rcases (base_even hodd).1 hb' with h5 | h5 <;> rw [h5, hh] at h4 <;> linarith
  rcases (base_even hodd).1 hb with h1 | h1 <;> rcases (base_even hodd).1 hb' with h2 | h2
  · rw [h1, h2]
  · exact (k (by rw [h1, h2, neg_neg])).elim
  · exact (k (by rw [h1, h2])).elim
  · rw [h1, h2]

/-- **The followers of the half of `j` stay on the row**, if `j` is on its base column or outside, whatever the other leader
signals. -/
theorem half_stay (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hb : b ≠ 0) (hl : Leads x b j) (h0 : 0 ≤ offs b (x j).1)
    (hρ : ∀ f, Inner n (x f).1 → Own b (x f).1 → (x f).2 = ρ) (hh : HalfHues x col b) (hi : Inner n (x i).1)
    (hio : Own b (x i).1) (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) : s = ((x i).1, 0) := by
  have hv := view_pts hQ
  have hji : j ≠ i := fun h => hi b hl.1 (h ▸ hl.2)
  rcases hs with ⟨-, H, -, ⟨-, h⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h', -⟩⟩⟩
  · exact h
  · exact absurd hi h
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  swap
  · exact absurd hi h'
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact ht
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  have hjb : (x j).1 = b := SevenOver.offs_zero (le_antisymm
    (not_lt.1 fun h => (hS.1 b hl.1 _ (hin _ (hQ.mem hji)) hl.2).2 (SevenStretch.outside_of_offs hb h)) h0)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b', hb', l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, ho, hfo, -⟩, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ, hR, -⟩ | ⟨-, ht⟩⟩⟩
  · -- a signal comes from the own leader only
    exfalso
    obtain rfl := half_one hn hodd hc hi hl.1 hb' hio ho
    obtain ⟨g, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : g = j := Settle.lead_one hn hc ⟨hb', wide_of_near hnear⟩ hl
    have e1 := congrArg Prod.fst hsig
    exact SevenMixed.sig_off hb' ⟨(e i : ℕ), (e i).isLt, Settle.inner_at hn hc hi⟩ ho hfo k1 k2 (e1.symm.trans hjb)
  · exact ht
  · exact ht
  · -- a last signal needs a pattern
    exfalso
    obtain ⟨g, g', ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3⟩ := hh i
    have near : ∀ f, f ≠ i → Inner n (x f).1 ∧ Own b (x f).1 →
        |ρ - (x i).2 - (Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun f hf hf' => by
      have := (hR.1.1.2.1 _ (Finset.mem_insert_of_mem (hQ.mem hf)) hf'.1.foll).1
      change |(x f).2 - (x i).2 - (Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4 at this
      rwa [hρ f hf'.1 hf'.2] at this
    exact half_apart (mem_palette col g) (mem_palette col g') h3 (near g h1 h2) (near g' h1' h2')
  · exact ht

/-- **A leader below the home line of its half breaks, and stays below it.** -/
theorem half_low (hn : 5 ≤ n) (hb : b ≠ 0) (hl : Leads x b j) (hH : ∀ H, ¬ HomeX x H)
    (hno : ∀ a ∈ palette col, ¬ Sound n (palette col) (insert (((x j).1, 0), a) Q))
    (hQ : Sight (lower (x j).2 x) col j Q) (hs : GridStep σ n (palette col) Q (x j).1 s)
    (hT : Toward q (x j) (y' j) s) (h : Low x y b j ρ) : Low x y' b j ρ := by
  have hv := view_pts hQ
  obtain ⟨o, h', h0, h1, ⟨h2, h3⟩, -⟩ := h
  suffices key : o ≤ offs b s.1 ∧ s.2 ≤ 0 by
    obtain ⟨β, b0, b1, hz, -⟩ := hT
    refine ⟨o, h', h0, h1, ⟨h2, h3⟩, ?_, ?_⟩
    · rw [hz, part_fst, offs_mix hb]; exact le_mix b0 b1 h2 key.1
    · rw [hz, part_snd]; exact mix_le b0 b1 h3 (by show s.2 + (x j).2 ≤ h'; linarith [key.2])
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, -, ⟨h', -⟩ | ⟨-, hs⟩⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ((homeAt_iff hv).1 hH') (hH _)
  · exact absurd hl.2 (h' b hl.1)
  · rw [hs]; exact ⟨h2, le_rfl⟩
  · exact absurd hl.2 (h' b hl.1)
  have e1 := wide_unique hn hb' hl.1 hw' hl.2
  rw [e1] at hs
  rcases hs with ⟨⟨a, ha, hS⟩, -⟩ | ⟨-, v, -, hB⟩
  · exact absurd hS (hno a ha)
  have h02 := h0.2
  rcases hB with ⟨a, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3', -⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
    ⟨a, ⟨-, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨-, rfl⟩⟩⟩
  · exact ⟨h2, h3'.le⟩
  · exact ⟨h2, le_rfl⟩
  · exact ⟨by simp only; rw [offs_half hb]; linarith, le_rfl⟩
  · exact ⟨by simp only; rw [offs_out hb]; exact h02, le_rfl⟩
  · exact ⟨by simp only; rw [offs_half hb]; linarith, le_rfl⟩
  · exact ⟨h2, by show v - 2 * _ - 2 ≤ (0 : ℝ); linarith [not_le.1 h5]⟩

/-- **The half of the leader `j` rests on the row `ρ`**, and `j` has a pending break from its home line or is below it.  Nothing
is said about the other half and its leader. -/
structure HalfRow (x y : Fin n → ℝ × ℝ) (ρ b : ℝ) (j : Fin n) : Prop where
  foll : ∀ f, Inner n (x f).1 → Own b (x f).1 → (x f).2 = ρ ∧ (y f).2 = ρ
  lead : Leads x b j
  low : Pend x y b j ρ ∨ Low x y b j ρ

/-- Below the home line there is no homecoming, whatever the other half does. -/
theorem half_no_home (hρ : ∀ f, Inner n (x f).1 → Own b (x f).1 → (x f).2 = ρ) (hh : HalfHues x col b) (hl : Leads x b j)
    (h : Low x y b j ρ) (H : ℝ) : ¬ HomeX x H := by
  intro hH
  obtain ⟨g, -, -, ⟨hg, -⟩, -⟩ := hh j
  have e1 := (hρ g hg.1 hg.2).symm.trans (hH.1 g hg.1)
  obtain ⟨o, h', -, h1, ⟨h2, h3⟩, -⟩ := h
  have a := (hH.2.1 b j hl).2
  linarith

/-- Below the home line no view is sound, whatever the other half does. -/
theorem half_blind (hn : 5 ≤ n) (hc : Cells x e) (hb : b ≠ 0)
    (hρ : ∀ f, Inner n (x f).1 → Own b (x f).1 → (x f).2 = ρ) (hh : HalfHues x col b) (hl : Leads x b j)
    (h : Low x y b j ρ) (i : Fin n) (v : ℝ) {a : Fin m} (ha : a ∈ palette col) {S : GridView m}
    (hS : ∀ q, q ∈ S ↔ ∃ j, q = (((x j).1, (x j).2 - v), if j = i then a else col j)) : ¬ Sound n (palette col) S := by
  obtain ⟨g, g', ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3⟩ := hh i
  refine half_unsound (hue := fun j => if j = i then a else col j) hn hc hb hρ hl h h2 h2' (fun k => ?_) ?_ hS
  · by_cases hk : k = i
    · simp only [hk, ite_true]; exact ha
    · simp only [hk, ite_false]; exact mem_palette col k
  · simp only [h1, h1', ite_false]; exact h3

end grid

/-! ## The run -/

section runs

open SevenOver (Looking unit_event)
open SevenSpacedReturns (carry)
open SevenCalls (Even even_of home_or_pend)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}

/-- A follower does not leave its column. -/
theorem same_abs (D : Even r α c e) {t : ℕ} (t' : ℕ) {f : Fin w.1.n} (h : Inner w.1.n (placesAt r α c t f).1) :
    (placesAt r α c t' f).1 = (placesAt r α c t f).1 := by
  rw [Settle.inner_at D.n5 (D.cells t) h, Settle.inner_at D.n5 (D.cells t') (D.inner t' h)]

theorem hues_at (D : Even r α c e) {b : ℝ} {t : ℕ} (t' : ℕ) (h : HalfHues (placesAt r α c t) w.1.col b) :
    HalfHues (placesAt r α c t') w.1.col b := fun i => by
  obtain ⟨g, g', h1, ⟨⟨h2, h3⟩, h4, h5⟩, h6⟩ := h i
  exact ⟨g, g', h1, ⟨⟨D.inner t' h2, by rw [same_abs D t' h2]; exact h3⟩, D.inner t' h4, by rw [same_abs D t' h4]; exact h5⟩, h6⟩

/-- **When the leader of a half that rests on the row is below the home line, no view of any robot is good.** -/
theorem half_unseen (D : Even r α c e) {t : ℕ} {ρ b : ℝ} {j : Fin w.1.n} (hh : HalfHues (placesAt r α c t) w.1.col b)
    (h : HalfRow (placesAt r α c t) (aimsAt r α c t) ρ b j) (hlow : Low (placesAt r α c t) (aimsAt r α c t) b j ρ)
    (i : Fin w.1.n) : ¬ Sees r α c t i := by
  have hρ := fun f hf ho => (h.foll f hf ho).1
  rintro (⟨H, hi⟩ | ⟨a, ha, hi⟩)
  · exact half_no_home hρ hh h.lead hlow H ((Even.home_iff t H).1 hi)
  · refine half_blind D.n5 (D.cells t) (D.ne0 h.lead.1) hρ hh h.lead hlow i 0 ha (fun q => ?_) hi
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, -, rfl⟩; exact ⟨k, by rw [sub_zero]; rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, Finset.mem_univ _, by rw [sub_zero]; rfl⟩

/-- **One event keeps the state of the half**, if the break is not complete; a leader below the home line stays below it. -/
theorem half_next (D : Even r α c e) {t : ℕ} {ρ b : ℝ} {j : Fin w.1.n} (hh : HalfHues (placesAt r α c t) w.1.col b)
    (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (h : HalfRow (placesAt r α c t) (aimsAt r α c t) ρ b j) :
    HalfRow (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ρ b j ∧
      (Low (placesAt r α c t) (aimsAt r α c t) b j ρ → Low (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) b j ρ) := by
  have hb := D.ne0 h.lead.1
  have hc := D.cells t
  have hρ := fun f hf ho => (h.foll f hf ho).1
  have h0 : 0 ≤ offs b (placesAt r α c t j).1 := by
    rcases h.low with ⟨h0, -⟩ | ⟨o, -, h0, -, ⟨h1, -⟩, -⟩
    · exact h0
    · exact h0.1.trans h1
  have low : Low (placesAt r α c t) (aimsAt r α c t) b j ρ → Low (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) b j ρ := by
    intro hl
    rcases D.event t j with ⟨β, b0, b1, h1, h3⟩ | ⟨hx, -, -, Q, σ, z, hQ, hs, hT⟩
    · exact hl.move hb b0 b1 h1 h3
    · rw [hx]
      exact half_low D.n5 hb h.lead (half_no_home hρ hh h.lead hl)
        (fun a ha => half_blind D.n5 hc hb hρ hh h.lead hl j _ ha (view_all hQ a)) hQ hs hT hl
  refine ⟨⟨fun f hf ho => ?_, D.lead _ h.lead, ?_⟩, low⟩
  · have hf' := D.inner t hf
    rw [same_abs D (t + 1) hf'] at ho
    obtain ⟨f1, f2⟩ := h.foll f hf' ho
    rcases D.event t f with ⟨β, -, -, h1, h3⟩ | ⟨hx, -, -, Q, σ, z, hQ, hs, hT⟩
    · exact ⟨by rw [h1, part_snd, f1, f2]; ring, by rw [h3]; exact f2⟩
    · exact ⟨by rw [hx]; exact f1, (Even.stay_height (D.q0 t) hT
        (half_stay D.n5 D.even hc hb h.lead h0 hρ hh hf' ho hW hQ hs)).trans f1⟩
  · rcases h.low with hP | hl
    · rcases D.event t j with ⟨β, b0, b1, h1, h3⟩ | hL
      · exact hP.move hb b0 b1 h1 h3
      · exact absurd hL.2.1 hP.ne
    · exact .inr (low hl)

/-- **The last good view.**  Even `n`, two hues remain in each half; some leader is outside at every time from `s` to `u`; at `u`,
four epochs after `s`, a view is good, and the start is not over; `v` is one epoch later.  Then from `v` on no view is good as
long as no break has been complete since `u`, **whether a leader is outside after `u` or not**. -/
theorem last_good (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hh : ∀ b, Base w.1.n b → HalfHues (placesAt r α c 0) w.1.col b) {s u v : ℕ}
    (hfar : ∀ t, s ≤ t → t ≤ u → Far (placesAt r α c t)) (E : r.EpochsBetween 4 s u) (su : s ≤ u)
    (hO : ∀ t ≤ u, ¬ Over r α c t) {i : Fin w.1.n} (hu : Sees r α c u i) (E' : r.EpochsBetween 1 u v) {t : ℕ} (hvt : v ≤ t)
    (hW : ∀ t', u ≤ t' → t' ≤ t → ¬ ∃ h, WaitX (placesAt r α c t') h) (i' : Fin w.1.n) : ¬ Sees r α c t i' := by
  obtain ⟨e, D⟩ := even_of hδ hr hn h2 hodd hF
  obtain ⟨ρ, hρ⟩ := Even.good (hfar u su le_rfl) hu
  obtain ⟨q1, q2⟩ := D.quiet hfar E hO u le_rfl le_rfl
  obtain ⟨b, j, hj, hP⟩ := (home_or_pend hρ q1 q2).resolve_left fun h => hO u le_rfl (.inr (.inr h))
  have hh' : ∀ t, HalfHues (placesAt r α c t) w.1.col b := fun t => hues_at D t (hh b hj.1)
  obtain ⟨T, ET, hTv⟩ := E'
  have hTv : T ≤ v := hTv
  have uT := ET.1
  have h0 : HalfRow (placesAt r α c u) (aimsAt r α c u) ρ b j :=
    ⟨fun f hf _ => ⟨hρ.1 f hf, (q1 f hf).trans (hρ.1 f hf)⟩, hj, .inl hP⟩
  have all : ∀ p, u ≤ p → p ≤ t → HalfRow (placesAt r α c p) (aimsAt r α c p) ρ b j := fun p a a' =>
    carry (S := fun p => HalfRow (placesAt r α c p) (aimsAt r α c p) ρ b j) a h0 fun p' a1 a2 h =>
      (half_next D (hh' p') (hW p' a1 (by omega)) h).1
  obtain ⟨p, p', up, pq, qT, hlp, -⟩ := ET.2 j
  have hLp : Looking r α c p j := (unit_event D.pos D.adm D.n5 D.two (D.stay p).framed).2.2 j hlp
  have hlow : Low (placesAt r α c p) (aimsAt r α c p) b j ρ :=
    (all p up (by omega)).low.resolve_left fun h => h.ne hLp.2.1
  have hlow' : Low (placesAt r α c t) (aimsAt r α c t) b j ρ :=
    carry (S := fun p => Low (placesAt r α c p) (aimsAt r α c p) b j ρ) (by omega) hlow fun p' a1 a2 h =>
      (half_next D (hh' p') (hW p' (by omega) (by omega)) (all p' (by omega) (by omega))).2 h
  exact half_unseen D (hh' t) (all t (by omega) le_rfl) hlow' i'

/-- **Every slow return but the last one comes from the inside.**  Even `n`, two hues remain in each half.  If no break is complete
from the good view of the return `i` to that of the return `i + 1`, then in any four epochs that end at the good view of the
return `i` there is a time at which no leader is outside its base. -/
theorem touch (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hh : ∀ b, Base w.1.n b → HalfHues (placesAt r α c 0) w.1.col b) {l : Fin w.1.n} {E N : ℕ} (hE : 1 ≤ E) {a b : ℕ → ℕ}
    (hR : SevenSlowReturns.Slow r α c l E N a b) {i : ℕ} (hi : i + 1 < N)
    (hW : ∀ t, b i ≤ t → t ≤ b (i + 1) → ¬ ∃ h, WaitX (placesAt r α c t) h) {s : ℕ} (hs : s ≤ b i)
    (E4 : r.EpochsBetween 4 s (b i)) :
    ∃ t, s ≤ t ∧ t ≤ b i ∧ ∀ β k, Leads (placesAt r α c t) β k → ¬ Outside β (placesAt r α c t k).1 := by
  by_contra hno
  obtain ⟨-, -, -, g0, g1⟩ := hR.1.1 i (by omega)
  obtain ⟨-, -, -, g2, -⟩ := hR.1.1 (i + 1) hi
  refine last_good hδ hr hn h2 hodd hF hh (fun t a1 a2 => ?_) E4 hs g1 g0
    (epochs_earlier (hR.1.2 i hi) (epochs_fewer (hR.2 _ hi) hE)) le_rfl hW l g2
  by_contra hf
  exact hno ⟨t, a1, a2, fun β k hk ho => hf ⟨β, k, hk, ho⟩⟩

end runs

end SevenInsideReturns

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
