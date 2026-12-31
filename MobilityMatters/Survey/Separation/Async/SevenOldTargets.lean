module

public import MobilityMatters.Survey.Separation.Async.SevenAfterPhase

@[expose] public section

/-!
# Seventh revision for `separation/async`: targets older than `s`, and calls for a wrong rank cost one loss only (even `n`)

Hub task 7250, which continues tasks 7240 and 7249 (`Async/SevenRoundExits.lean`, `Async/SevenAfterPhase.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (signals and last signals: p. 188).
**The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that
the paper is right or wrong.  No survey row is booked.

**`SevenDrift.LowWide` is NOT decided here, neither proved nor refuted.**  Item (1) of the task is proved.  Of item (2) the loss is bounded without a
bound for the number `N` of calls; `N` itself is not bounded.  Item (3), a low follower of the other half, is open.

`κ` is the number of colours; heights are in grid units; `row Ξ k = Ξ - k - 1/2`.  `f` is *low* for `l` (`SevenLowWide.Low`): its target
is not above its place, and place and target of `l` are more than `3/4` above its place.

*The premises of a run* are: the start is a frame, `n ≥ 5`, two colours, `b ≠ 0` (so `n` is even), no clean state and no complete break up to the time `u`.
At time `s`: `l` leads `b`, is not outside its base, and has place and target at or above `B`; `f` is a follower of **the half of `l`**, low for `l`, with a target
not below the last row under `B`; `g ≠ f` is **any** other follower of this half, low or not, with a target not above its place and not below its row under
`B - (κ - 1)`.  *The way out* `Ends`: strictly before `u` the leader is `SevenAfterPhase.Sunk` to `f` or to `g`, or one of the two is
`SevenSecondRound.Raised`.  `M` counts the last phases that lower `f` or `g`.

| source | Lean | status |
|---|---|---|
| the followers' half of `Span`, with free constants | `SevenDrift.LowWide C₁ C₂` | STATED ONLY (there), OPEN for large constants; not used here |
| p. 188, one *Look* of a leader over a low follower of its half: when it moves in a sound view under `Ξ`, **every** follower of the half is at or below `Ξ`, and its target is at most `1/3` below `Ξ` | `SevenOldTargets.top_look` | PROVED (one *Look*); premises: the cells (`FCol`), `n ≥ 5`, `b ≠ 0`, `offs ≤ 0`, a low follower |
| **item (1)**: from one epoch after `s` on, each robot has taken a new target since `s`, or rests at the target it had at `s` | `SevenOldTargets.old_used` | PROVED for all `n ≥ 5`; premises: the start is a frame, two colours |
| **item (2), the loss**: every new target is at most `κ - 1/2 + M/2` below the last row under `B`, with **any number** of calls of `f` for a wrong rank | `SevenOldTargets.mate_floor` | PROVED, the premises of a run; way out: `Ends` |
| when some follower takes a new target, the **place** of every follower is at most `2 κ - 3/2 + M/2` below the last row under `B` | `SevenOldTargets.place_floor` | PROVED, the premises of a run; way out: `Ends` |
| **item (1), the floor for all targets**: from one epoch after `s` on, and as long as some follower still takes a new target later, the target of every follower, also one older than `s`, is at most `2 κ - 3/2 + M/2` below the last row under `B` | `SevenOldTargets.old_floor` | PROVED, the premises of a run; way out: `Ends` |
| item (2): a bound for `N`, the number of calls of `f` for a wrong rank, or a run in which `N` grows without a bound | | NOT PROVED, no such run given |
| item (3): a low follower `f` of the other half | | NOT PROVED |
| a bound for `M` | | NOT PROVED |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

No open statement is a hypothesis.  `f`, `g` and `l` have premises about their targets at time `s`; nothing is assumed about the old targets of the other
robots.  Against `SevenAfterPhase.phase_floor` the count `N (κ - 1)` is replaced by one `κ - 1`, at the price of a second follower `g` in the way out; against
`two_phase_floor` the follower `g` need not be low.  For even `n` such a `g ≠ f` always exists (`SevenSecondRound.mate`).

## Why it holds

* **The loss is paid once.**  Before `l` moves in a sound view its way is over `B`, so every signal has a level at least `B`, and `f` is not sent below the last row
  under `B`.  When `l` moves in a sound view under `Ξ`, `f` is on its row under `Ξ` and `g` is at or below `Ξ`.  From then on a signal for a wrong rank
  needs a level `Ξ' > Ξ`, and then `g` is exactly on its row under `Ξ'`.  So `g` is low too, and its own target is not below its row under the lower level: at the
  next sound view `g` holds the level, however deep `f` was sent.
* **Old targets.**  A new target comes from a view in which every other follower is on its row, on `Ξ`, or between the two (`SevenSecondRound.level_look`).  So a
  follower that stands deep keeps all others from new targets.  In one epoch each robot looks once, and then it has reached its old target.

## Search: evidence, not a proof

The program of task 7249 (residues modulo a 61-bit prime with a double beside them; signs from the double; a state is dropped after a comparison of
unequal numbers closer than `10⁻⁹`) with a record for every ordered pair `f ≠ g` of one half; 430 runs of 2 to 3 seconds, about 5 CPU-minutes; `n = 6` and
`n = 8`, each with 2 and with 3 colours.

* **Idle starts**, as every run in the model has (the places are chosen freely): `9.6·10⁶` new targets and `4.3·10⁷` places tested, no violation; 198 of 215
  runs ended by themselves.
* **Planted old targets** up to 32 below: `6.1·10⁶` new targets and `2.7·10⁷` places, no violation; 150 of 215 runs ended.  That a run reaches these states late
  is not claimed.
* From idle starts no signal gave a new target below the last row under `B`; from planted old targets with 3 colours one was `1/6` below it.  So the loss
  is not always `0`; whether `κ - 1` can occur is not known.  The most calls of `f` for a wrong rank
  while no other follower of the half was low were 3.
* **Control**: the transient homecoming of task 7160 is found for all 14 colourings.  Sixteen short runs with `n = 5` gave no violation, so they are no control.
* Limits: robots stop only at special heights; states with a leader out over a low follower were dropped.

## What is left (a flat list)

1. What follows `Sunk` and `Raised` on runs (task 7256).
2. Bounds for `N` and `M`.
3. The premise on the old target of `g`: if it is deeper than the row of `g` under `B - (κ - 1)`, only `phase_floor` with its `N` applies.
4. A low follower `f` of the other half.
5. The constant `2 κ - 3/2` of `place_floor` and `old_floor`: not shown to be least.
6. `LowWide` for even `n`.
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

namespace SevenOldTargets

open SevenSpan (Look plc tgt)
open SevenLowWide (Low Kept InDisc offs_sign)
open SevenSecondRound (New Raised)
open SevenRoundExits (Held TooLow col_of)
open SevenAfterPhase (Side Sunk Lowered lows)

/-! ## One *Look* of a leader, and all followers of its half -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g l : Fin n} {z p : ℝ × ℝ} {b Ξ : ℝ}

/-- Inside its base, a point of the disc of `Ξ` is at most `1/3` below `Ξ`. -/
theorem disc_height (hb : Base n b) (h : InDisc e col b Ξ p) (hin : offs b p.1 < 0) : Ξ - 1 / 3 ≤ p.2 := by
  have key : (p.1 - b) ^ 2 + (p.2 - Ξ) ^ 2 ≤ 1 / 9 := by
    rcases h.2 with h | h | h
    · exact absurd hin (not_lt.2 h)
    · exact h.le
    · exact (SevenLowWide.fair_circle hb h).1.le
  nlinarith [sq_nonneg (p.1 - b)]

/-- **A way in the disc of `Ξ` that begins inside the base and does not go outside** ends at most `1/3` below `Ξ`. -/
theorem kept_height (hb : Base n b) (h0 : b ≠ 0) (h : Kept e col b Ξ p z) (hin : offs b p.1 < 0) (hz : offs b z.1 ≤ 0) :
    Ξ - 1 / 3 ≤ z.2 := by
  have h1 := disc_height hb h.start hin
  by_contra h2
  rw [not_le] at h2
  have q0 : 0 < p.2 - z.2 := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (Ξ - 1 / 3 - z.2) / (2 * (p.2 - z.2)) := ⟨_, rfl⟩
  have g0 : 0 < γ := by rw [hγ]; exact div_pos (by linarith) (by linarith)
  have g1 : γ * (2 * (p.2 - z.2)) = Ξ - 1 / 3 - z.2 := by rw [hγ]; exact div_mul_cancel₀ _ (by positivity)
  have g2 : γ ≤ 1 / 2 := by
    rw [hγ, div_le_iff₀ (by linarith)]; linarith
  have h3 := disc_height hb (h (1 - γ) (by linarith) (by linarith)) (by
    rw [SevenLevels.offs_part h0]
    nlinarith [mul_pos g0 (neg_pos.2 hin), mul_nonneg (by linarith : 0 ≤ 1 - γ) (neg_nonneg.2 hz)])
  have h4 : (partWay p z (1 - γ)).2 = p.2 + (1 - γ) * (z.2 - p.2) := rfl
  rw [h4] at h3
  nlinarith

/-- **One *Look* of a leader over a low follower `f` of its half, and all others of the half**, `b ≠ 0`, not outside.  Place and target are
on or outside its base column; or it keeps its height and goes no further inside; or there is a level `Ξ` such that every low
follower of the half is exactly on its row under `Ξ`, **every** follower of the half is at or below `Ξ`, the new way is in the disc of `Ξ`,
and the new target is at most `1/3` below `Ξ`. -/
theorem top_look (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hin : offs b (x l).1 ≤ 0)
    (hf : Inner n (x f).1) (ho : Own b (x f).1) (hlow : (x f).2 + 3 / 4 < (x l).2) (hL : SevenTrueBreaks.Sees col x l z) :
    (0 ≤ offs b (x l).1 ∧ 0 ≤ offs b z.1) ∨ (z.2 = (x l).2 ∧ offs b (x l).1 ≤ offs b z.1) ∨
      ∃ Ξ, (∀ g, Inner n (x g).1 → Own b (x g).1 → (x g).2 + 3 / 4 < (x l).2 → (x g).2 = row Ξ (rk (palette col) (col g))) ∧
        (∀ g, Inner n (x g).1 → Own b (x g).1 → (x g).2 ≤ Ξ) ∧ Kept e col b Ξ (x l) z ∧ Ξ - 1 / 3 ≤ z.2 := by
  have hL' : Look col x l z := by obtain ⟨Q, σ, β, t, -, h⟩ := hL; exact ⟨Q, σ, β, t, h⟩
  have o0 : ∀ {u : ℝ}, u = b → 0 ≤ offs b u := fun {u} h => by rw [h, offs_sign h0, sub_self, mul_zero]
  by_cases hx : (x l).1 = b
  · have on : ∀ (h β : ℝ), (partWay (x l) (b, h) β).1 = b := fun h β => by unfold partWay; simp only; rw [hx]; ring
    rcases SevenAfterPhase.leader_base hn hc hl h0 hx hL' with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h1, h2, h3⟩ | ⟨Ξ, β, -, -, h, -⟩ |
      ⟨Ξ, h', β, -, -, h, -⟩
    · exact .inl ⟨o0 hx, h⟩
    · exact .inl ⟨o0 hx, o0 h⟩
    · refine .inr (.inr ⟨_, fun g hg hgo hgl => (h1 g hg hgo).resolve_left fun h => by linarith, fun g hg hgo => ?_, h3, h2⟩)
      rcases h1 g hg hgo with h | h
      · exact h.le
      · rw [h]; unfold row; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ rk (palette col) (col g))]
    · exact .inl ⟨o0 hx, o0 (by rw [h]; exact on _ _)⟩
    · exact .inl ⟨o0 hx, o0 (by rw [h]; exact on _ _)⟩
  have hin' : offs b (x l).1 < 0 := lt_of_le_of_ne hin fun h => hx (by
    rw [offs_sign h0] at h
    rcases mul_eq_zero.1 h with h | h
    · rcases sign_cases h0 with h' | h' <;> rw [h'] at h <;> norm_num at h
    · linarith)
  rcases SevenRoundExits.leader_look hn hc hl h0 hin hf ho hlow hL' with h | h | ⟨Ξ, h1, h2⟩
  · exact .inr (.inl h)
  · exact absurd h.1 hx
  have hfr := h1 f hf ho hlow
  suffices H : (z.2 = (x l).2 ∧ offs b (x l).1 ≤ offs b z.1) ∨ ((∀ g, Inner n (x g).1 → (x g).2 ≤ Ξ) ∧ offs b z.1 ≤ 0) by
    rcases H with h | ⟨h3, h4⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨Ξ, h1, fun g hg _ => h3 g hg, h2, kept_height hl.1 h0 h2 hin' h4⟩)
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, rfl⟩ := hL
  have hne : ∀ {g}, Inner n (x g).1 → g ≠ l := fun hg h => SevenSpan.not_lead hg (h ▸ hl)
  have hm : ∀ {g}, Inner n (x g).1 → (lower (x l).2 x g, col g) ∈ Q := fun hg => hQ.mem (hne hg)
  have low2 : (lower (x l).2 x f).2 < -(3 / 4) := by show (x f).2 - (x l).2 < _; linarith
  have stay : t = ((x l).1, 0) → ((partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 ∧
      offs b (x l).1 ≤ offs b (partWay (x l) (t.1, t.2 + (x l).2) β).1) := fun h => by
    rw [h, SevenSpan.way_self]; exact ⟨rfl, le_rfl⟩
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨-, g, -, ht⟩ | ⟨-, ht⟩⟩
  · exfalso
    have a1 := hH.2.1 _ (mem_pts.2 (.inl rfl)) b hl.1 hl.2
    have a2 : (lower (x l).2 x f).2 = H := hH.1 _ (mem_pts.2 (.inr ⟨_, hm hf, rfl⟩)) hf
    have a3 : (0 : ℝ) = H + offs b (x l).1 / 4 := a1.2
    linarith
  · rcases ht with ⟨hu, -⟩ | ⟨-, ht⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · exact .inl (stay ht)
  rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases ht with ⟨⟨c, hcK, hS⟩, ht⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  · -- a sound view
    right
    have hone : ∀ q ∈ Q, ¬ Wide q.1.1 b' := fun q hq hw => by
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      exact hj (SevenSpan.lead_one hn hc ⟨hb', hw⟩ hl)
    have hF : Facts n (palette col) Q (x l).1 := Settle.facts_of (x := lower (x l).2 x) hn hc hQ
    have hout := SevenSeen.sound_in hσ hF hb' hw' hone hS ht
    rw [Settle.out_side h0, ← offs_sign h0, not_lt] at hout
    refine ⟨?_, ?_⟩
    · have r1 : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette _ f)
      have at_ : ∀ g, Inner n (x g).1 → (x g).2 = (lower (x l).2 x g).2 + (x l).2 := fun g _ => by
        show _ = (x g).2 - (x l).2 + (x l).2; ring
      have e1 := at_ f hf
      intro g hg
      have r2 : (1 : ℝ) ≤ rk (palette col) (col g) := by exact_mod_cast rk_pos (mem_palette _ g)
      have e2 := at_ g hg
      unfold row at hfr
      obtain ⟨-, Ξ', hI | hI⟩ := hS
      · have a : ∀ j, Inner n (x j).1 → row Ξ' (rk (palette col) (col j)) ≤ (lower (x l).2 x j).2 ∧ (lower (x l).2 x j).2 ≤ Ξ' :=
          fun j hj => by
            have r3 : (0 : ℝ) ≤ rk (palette col) (col j) := Nat.cast_nonneg _
            rcases hI.2.1 _ (Finset.mem_insert_of_mem (hm hj)) hj.foll with (h | h) | ⟨_, -, -, ⟨h, h'⟩, -⟩
            · have h : (lower (x l).2 x j).2 = Ξ' := h
              rw [h]; unfold row; constructor <;> linarith
            · have h : (lower (x l).2 x j).2 = row Ξ' (rk (palette col) (col j)) := h
              rw [h]; unfold row; constructor <;> linarith
            · exact ⟨h.le, h'.le⟩
        have a1 := (a f hf).1
        have a2 := (a g hg).2
        unfold row at a1
        linarith
      · have a : ∀ j, Inner n (x j).1 → |(lower (x l).2 x j).2 - row Ξ' (rk (palette col) (col j))| ≤ 1 / 4 := fun j hj =>
          (hI.1 _ (Finset.mem_insert_of_mem (hm hj)) hj.foll).1
        have a1 := (abs_le.1 (a f hf)).1
        have a2 := (abs_le.1 (a g hg)).2
        unfold row at a1 a2
        linarith
    · rw [SevenLevels.offs_part h0]
      show _ + β * (offs b' t.1 - _) ≤ 0
      nlinarith [mul_nonneg b0 (neg_nonneg.2 hout), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 hin)]
  · -- a view that is not sound: the leader goes out
    left
    have hwφ : w ≤ (lower (x l).2 x f).2 := hw _ (inner_tidy (hm hf) hf) hf.foll
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨h, -⟩⟩⟩
    · exfalso; linarith
    · exfalso; linarith
    · have o : offs b' t.1 = 1 / 2 := by
        rw [ht, offs_sign h0]; unfold outward; rw [ite_eq_right h0]; simp only
        rcases sign_cases h0 with h | h <;> rw [h] <;> ring
      refine ⟨by rw [ht]; unfold partWay; simp only; ring, ?_⟩
      rw [SevenLevels.offs_part h0]
      show _ ≤ _ + β * (offs b' t.1 - _)
      rw [o]
      nlinarith [mul_nonneg b0 (by linarith : 0 ≤ 1 / 2 - offs b' (x l).1)]
    · exact absurd ⟨by linarith, by linarith⟩ h

end look

/-! ## The state of the pair of a low follower and another follower of its half -/

section state

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g l : Fin n} {b B : ℝ}

/-- **The way of the leader `l`, seen from two followers `f`, `g` of its half**, for a level `B` and its lower level `D`.  Either `l` has not yet moved in a
sound view: its way is over `B` or on and outside its base column, and the target of `f` is not below the last row under `B`; or its way is on and outside
its base column; or it is in the disc of one level `Ξ ≥ D`, with a target at most `1/3` below, `f` is not above its row under `Ξ`, and `g` is not above `Ξ`. -/
def Way (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b B D : ℝ) (l f g : Fin n) (x y : Fin n → ℝ × ℝ) : Prop :=
  (Side e col b B (x l) (y l) ∧ row B (palette col).card ≤ (y f).2) ∨ (0 ≤ offs b (x l).1 ∧ 0 ≤ offs b (y l).1) ∨
    ∃ Ξ, D ≤ Ξ ∧ Kept e col b Ξ (x l) (y l) ∧ Ξ - 1 / 3 ≤ (y l).2 ∧ (x f).2 ≤ row Ξ (rk (palette col) (col f)) ∧ (x g).2 ≤ Ξ

/-- **The state of a low follower `f` and any other follower `g` of its half**, with the lower level `D = B - (κ - 1)`: the target of `g` is not
above its place and not below its row under `D`; the target of `f` is not below the last row under `D`, and not below its own row under `D` unless
`g` is low too. -/
def Inv (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b B : ℝ) (l f g : Fin n) (x y : Fin n → ℝ × ℝ) : Prop :=
  row (B - ((palette col).card - 1)) (rk (palette col) (col g)) ≤ (y g).2 ∧ (y g).2 ≤ (x g).2 ∧
    row (B - ((palette col).card - 1)) (palette col).card ≤ (y f).2 ∧
    (row (B - ((palette col).card - 1)) (rk (palette col) (col f)) ≤ (y f).2 ∨ Low x y g l) ∧
    Way e col b B (B - ((palette col).card - 1)) l f g x y

theorem Way.mono {B' D D' : ℝ} (h : Way e col b B D l f g x y) (hB : B' ≤ B) (hD : D' ≤ D) : Way e col b B' D' l f g x y :=
  h.imp (fun h => ⟨h.1.mono hB, by have := h.2; unfold row at this ⊢; linarith⟩) (.imp_right fun ⟨Ξ, h1, h2⟩ => ⟨Ξ, hD.trans h1, h2⟩)

theorem Inv.mono {B' : ℝ} (h : Inv e col b B l f g x y) (hB : B' ≤ B) : Inv e col b B' l f g x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, h2, ?_, h4.imp_left fun h4 => ?_, h5.mono hB (by linarith)⟩
  · unfold row at h1 ⊢; linarith
  · unfold row at h3 ⊢; linarith
  · unfold row at h4 ⊢; linarith

/-- In each of its three states the way of `l` is as good as held over `D`. -/
theorem Way.side {D : ℝ} (h : Way e col b B D l f g x y) (hD : D ≤ B) : Side e col b D (x l) (y l) := by
  rcases h with ⟨h, -⟩ | h | ⟨Ξ, h1, h2, -⟩
  · exact h.mono hD
  · exact .inr h
  · exact .inl (.inr ⟨Ξ, h1, h2⟩)

end state

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- A new target comes from a *Look* that sees the rules of the program. -/
theorem sees_of_new {e : Fin w.1.n ≃ Fin w.1.n} (D : SevenSeen.Team r α c e) {t : ℕ} {i : Fin w.1.n} (h : New r α c i t) :
    SevenTrueBreaks.Sees w.1.col (plc r α c t) i (tgt r α c (t + 1) i) :=
  (D.look (SevenSeen.looks_of_new D.adm fun h' => h (by unfold tgt shape; rw [h']))).2.2

variable (hδ : 0 < δ) (hF : Framed α c (r.posAt 0) (aimAt r 0)) {b : ℝ} (h0 : b ≠ 0) {f g l : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n}
  (D : SevenSeen.Team r α c e)
include hδ hF h0 D

/-- **One new target of `g`** in the state `Inv`: not below its row under the lower level, or a last phase has lowered `g`, by at most `1/2`. -/
theorem mate_target {t : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c t) (hl : Leads (plc r α c t) b l) (hfg : g ≠ f)
    (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hg : Inner w.1.n (plc r α c t g).1)
    (hgo : Own b (plc r α c t g).1) (low : Low (plc r α c t) (tgt r α c t) f l)
    (I : Inv e w.1.col b B l f g (plc r α c t) (tgt r α c t)) :
    row (B - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c (t + 1) g).2 ∨
      (Lowered r α c g t ∧
        row (B - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col g)) - 1 / 2 ≤ (tgt r α c (t + 1) g).2) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := I
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  by_cases hN : New r α c g t
  swap
  · rw [not_not.1 hN]; exact .inl i1
  rcases SevenAfterPhase.follower_new hδ D.adm D.n5 D.two hF h0 he hW hl hg hgo hN with ⟨hA, h1⟩ | ⟨Ξ, k, k1, k2, hs, hgood, hz⟩
  · rcases le_or_gt (plc r α c t g).2 (tgt r α c (t + 1) g).2 with h | h
    · exact .inl ((i1.trans i2).trans h)
    · exact .inr ⟨⟨hN, hA, h⟩, by linarith⟩
  left
  have hx := col_of (he t) hg
  have hgf : Foll w.1.n ((e g : ℕ) - half w.1.n) := hx ▸ hg.foll
  have hoo : Own b ((e g : ℕ) - half w.1.n) := hx ▸ hgo
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette _ g)
  have k2' : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
  rcases i5 with ⟨h, -⟩ | h | ⟨Ξ₀, c1, c2, -, c4, -⟩
  · have a := h.sig hl.1 h0 hgf hoo k1 k2 hs
    unfold row at hz ⊢; linarith
  · have a := SevenLowWide.sig_inside (Ξ := Ξ) hl.1 h0 ⟨e g, (e g).isLt, rfl⟩ hoo hgf k1 k2
    rw [← hs] at a
    exact absurd h.1 (not_le.2 a)
  · have hle : Ξ ≤ Ξ₀ := by
      rcases hgood f hfg.symm hf ho with a | a
      · have := (SevenLowWide.sig_circle (Ξ := Ξ) hl.1 ⟨e g, (e g).isLt, rfl⟩ hoo hgf k1 k2).2.2
        rw [← hs] at this
        linarith [low.2.1]
      · rw [a] at c4; unfold row at c4; linarith
    obtain ⟨rfl, rfl⟩ := c2.start.right hl.1 h0 hgf hoo k1 k2 hs hle
    unfold row at hz ⊢; linarith

/-- **One new target of `f`** in the state `Inv`: `Inv` stays, for `B` less `1/2` if a last phase has lowered `f`. -/
theorem low_target {t : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c t) (hl : Leads (plc r α c t) b l) (hfg : g ≠ f)
    (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hg : Inner w.1.n (plc r α c t g).1)
    (hgo : Own b (plc r α c t g).1) (low : Low (plc r α c t) (tgt r α c t) f l)
    (hG : Low (plc r α c t) (tgt r α c t) g l → Low (plc r α c (t + 1)) (tgt r α c (t + 1)) g l)
    (I : Inv e w.1.col b B l f g (plc r α c t) (tgt r α c t)) (hN : New r α c f t) :
    Inv e w.1.col b (B - if Lowered r α c f t then 1 / 2 else 0) l f g (plc r α c (t + 1)) (tgt r α c (t + 1)) := by
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  obtain ⟨-, hx', -⟩ := hN.look D.adm D.n5 D.two (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le)
  have hj : ∀ j, j ≠ f → tgt r α c (t + 1) j = tgt r α c t j := by
    rcases SevenSpan.run_units D.adm D.n5 D.two (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le) with
      ⟨-, hy⟩ | ⟨i, β, -, -, -, -, hy⟩ | ⟨i, -, -, hj, -⟩
    · exact absurd (congrFun hy f) hN
    · exact absurd (congrFun hy f) hN
    · have : f = i := by by_contra h; exact hN (hj f h)
      subst this; exact hj
  have hlf : l ≠ f := fun h => SevenSpan.not_lead hf (h ▸ hl)
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette _ f)
  have r2 : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have s0 : (0 : ℝ) ≤ if Lowered r α c f t then 1 / 2 else 0 := by split_ifs <;> norm_num
  -- the state for a smaller `B`, if the new target of `f` is known to be high enough
  have mk : ∀ {s : ℝ}, 0 ≤ s → (row B (palette w.1.col).card ≤ (tgt r α c t f).2 → row (B - s) (palette w.1.col).card ≤ (tgt r α c (t + 1) f).2) →
      row (B - s - ((palette w.1.col).card - 1)) (palette w.1.col).card ≤ (tgt r α c (t + 1) f).2 →
      (row (B - s - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c (t + 1) f).2 ∨
        Low (plc r α c t) (tgt r α c t) g l) →
      Inv e w.1.col b (B - s) l f g (plc r α c (t + 1)) (tgt r α c (t + 1)) := fun {s} s0 a1 a2 a3 => by
    obtain ⟨i1, i2, i3, i4, i5⟩ := I
    refine ⟨?_, by rw [hj g hfg, hx']; exact i2, a2, a3.imp_right hG, ?_⟩
    · rw [hj g hfg]; unfold row at i1 ⊢; linarith
    · unfold Way
      rw [hx', hj l hlf]
      rcases i5 with ⟨h, h'⟩ | h | ⟨Ξ, h1, h2⟩
      · exact .inl ⟨h.mono (by linarith), a1 h'⟩
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨Ξ, by linarith, h2⟩)
  rcases SevenAfterPhase.follower_new hδ D.adm D.n5 D.two hF h0 he hW hl hf ho hN with ⟨hA, h1⟩ | ⟨Ξ, k, k1, k2, hs, hgood, hz⟩
  · obtain ⟨-, -, i3, i4, -⟩ := id I
    rcases le_or_gt (plc r α c t f).2 (tgt r α c (t + 1) f).2 with h | h
    · have a := low.1.trans h
      refine mk s0 (fun h' => ?_) ?_ (i4.imp_left fun h' => ?_)
      · unfold row at h' ⊢; linarith
      · unfold row at i3 ⊢; linarith
      · unfold row at h' ⊢; linarith
    · have hL : Lowered r α c f t := ⟨hN, hA, h⟩
      have a := low.1
      rw [ite_eq_left hL]
      refine mk (by norm_num) (fun h' => ?_) ?_ (i4.imp_left fun h' => ?_)
      · unfold row at h' ⊢; linarith
      · unfold row at i3 ⊢; linarith
      · unfold row at h' ⊢; linarith
  have hx := col_of (he t) hf
  have hff : Foll w.1.n ((e f : ℕ) - half w.1.n) := hx ▸ hf.foll
  have hoo : Own b ((e f : ℕ) - half w.1.n) := hx ▸ ho
  have k2' : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
  refine Inv.mono (B := B) ?_ (by linarith)
  have mk0 := mk (s := 0) le_rfl
  simp only [sub_zero] at mk0
  obtain ⟨-, i2, -, -, i5⟩ := id I
  rcases i5 with ⟨h, -⟩ | h | ⟨Ξ₀, c1, c2, c3, c4, c5⟩
  · have a := h.sig hl.1 h0 hff hoo k1 k2 hs
    refine mk0 (fun _ => ?_) ?_ (.inl ?_) <;> unfold row at hz ⊢ <;> linarith
  · have a := SevenLowWide.sig_inside (Ξ := Ξ) hl.1 h0 ⟨e f, (e f).isLt, rfl⟩ hoo hff k1 k2
    rw [← hs] at a
    exact absurd h.1 (not_le.2 a)
  · obtain ⟨-, -, a3⟩ := SevenLowWide.sig_circle (Ξ := Ξ) hl.1 ⟨e f, (e f).isLt, rfl⟩ hoo hff k1 k2
    have a4 := SevenLowWide.sig_floor w.1.n (palette w.1.col).card k b Ξ ((e f : ℕ) - half w.1.n)
    rw [← hs] at a3 a4
    have fin : row (B - ((palette w.1.col).card - 1)) (palette w.1.col).card ≤ (tgt r α c (t + 1) f).2 →
        (row (B - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c (t + 1) f).2 ∨
          Low (plc r α c t) (tgt r α c t) g l) → Inv e w.1.col b B l f g (plc r α c (t + 1)) (tgt r α c (t + 1)) := fun a2 a3 => by
      obtain ⟨i1, -⟩ := id I
      refine ⟨by rw [hj g hfg]; exact i1, by rw [hj g hfg, hx']; exact i2, a2, a3.imp_right hG, .inr (.inr ⟨Ξ₀, c1, ?_⟩)⟩
      rw [hx', hj l hlf]
      exact ⟨c2, c3, c4, c5⟩
    rcases le_or_gt Ξ Ξ₀ with hle | hgt
    · obtain ⟨rfl, rfl⟩ := c2.start.right hl.1 h0 hff hoo k1 k2 hs hle
      refine fin ?_ (.inl ?_) <;> unfold row at hz ⊢ <;> linarith
    · -- a wrong rank: `g` is exactly on its row, and so it is low
      have hgr := (hgood g hfg hg hgo).resolve_left fun h => by linarith
      have r3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette _ g)
      have a5 := c2.start.1
      refine fin ?_ (.inr ⟨i2, ?_, ?_⟩)
      · unfold row at hz ⊢; linarith
      · unfold row at hgr; linarith
      · unfold row at hgr; linarith

/-- **One event** in the state `Inv`: it stays, for `B` less `1/2` each time a last phase lowers `f` or `g`. -/
theorem inv_step {t : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c t) (hl : Leads (plc r α c t) b l) (hfg : g ≠ f)
    (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hg : Inner w.1.n (plc r α c t g).1)
    (hgo : Own b (plc r α c t g).1) (low : Low (plc r α c t) (tgt r α c t) f l) (hin : offs b (plc r α c t l).1 ≤ 0)
    (hG : Low (plc r α c t) (tgt r α c t) g l → Low (plc r α c (t + 1)) (tgt r α c (t + 1)) g l) (hR : ¬ Raised r α c g t)
    (I : Inv e w.1.col b B l f g (plc r α c t) (tgt r α c t)) :
    Inv e w.1.col b (B - ((if Lowered r α c f t then 1 / 2 else 0) + if Lowered r α c g t then 1 / 2 else 0)) l f g
      (plc r α c (t + 1)) (tgt r α c (t + 1)) := by
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  have s1 : (0 : ℝ) ≤ if Lowered r α c f t then 1 / 2 else 0 := by split_ifs <;> norm_num
  have s2 : (0 : ℝ) ≤ if Lowered r α c g t then 1 / 2 else 0 := by split_ifs <;> norm_num
  have hlf : l ≠ f := fun h => SevenSpan.not_lead hf (h ▸ hl)
  have hlg : l ≠ g := fun h => SevenSpan.not_lead hg (h ▸ hl)
  by_cases hNf : New r α c f t
  · exact (low_target hδ hF h0 D hW hl hfg hf ho hg hgo low hG I hNf).mono (by linarith)
  have hNf := not_not.1 hNf
  obtain ⟨i1, i2, i3, i4, i5⟩ := id I
  rcases SevenSpan.run_units D.adm D.n5 D.two (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le) with
    ⟨hx', hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx', hj, hK⟩
  · rw [hx', hy]; exact I.mono (by linarith)
  · refine Inv.mono (B := B) ?_ (by linarith)
    have down : ∀ {j : Fin w.1.n}, (tgt r α c t j).2 ≤ (plc r α c t j).2 →
        (tgt r α c t j).2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ (plc r α c t j).2 := fun {j} h1 => by
      by_cases h : j = i
      · subst h; rw [hi]; exact ⟨Settle.le_mix β0 β1 h1 le_rfl, Settle.mix_le β0 β1 le_rfl h1⟩
      · rw [hj j h]; exact ⟨h1, le_rfl⟩
    refine ⟨by rw [hy]; exact i1, by rw [hy]; exact (down i2).1, by rw [hy]; exact i3, i4.imp (fun h => by rw [hy]; exact h) hG, ?_⟩
    unfold Way
    rw [hy]
    by_cases h1 : l = i
    · subst h1
      rw [hi]
      rcases i5 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨Ξ, c1, c2, c3, c4, c5⟩
      · exact .inl ⟨h.move h0 β0 β1, h'⟩
      · exact .inr (.inl ⟨by rw [SevenLevels.offs_part h0]; exact Settle.le_mix β0 β1 h h', h'⟩)
      · exact .inr (.inr ⟨Ξ, c1, c2.move β0 β1, c3, (down low.1).2.trans c4, (down i2).2.trans c5⟩)
    · rw [hj l h1]
      exact i5.imp_right (.imp_right fun ⟨Ξ, c1, c2, c3, c4, c5⟩ => ⟨Ξ, c1, c2, c3, (down low.1).2.trans c4, (down i2).2.trans c5⟩)
  -- a robot looks
  have up : (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 := not_lt.1 fun h =>
    hR ⟨fun h' => by rw [h'] at h; exact absurd i2 (not_le.2 h), h⟩
  by_cases hNl : New r α c l t
  · have hli : l = i := by by_contra h; exact hNl (hj l h)
    subst hli
    refine Inv.mono (B := B) ?_ (by linarith)
    have hg' := hj g (Ne.symm hlg)
    refine ⟨by rw [hg']; exact i1, by rw [hx']; exact up, by rw [hNf]; exact i3, i4.imp (fun h => by rw [hNf]; exact h) hG, ?_⟩
    unfold Way
    rw [hx', hNf]
    rcases top_look D.n5 (he t) hl h0 hin hf ho low.2.1 (sees_of_new D hNl) with h | ⟨a1, a2⟩ | ⟨Ξ, a1, a2, a3, a4⟩
    · exact .inr (.inl h)
    · rcases i5 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨Ξ, c1, c2, c3, c4, c5⟩
      · exact .inl ⟨h.imp (fun h => h.out hl.1 h0 a1 a2) fun h => ⟨h.1, h.1.trans a2⟩, h'⟩
      · exact .inr (.inl ⟨h, h.trans a2⟩)
      · exact .inr (.inr ⟨Ξ, c1, Kept.out hl.1 h0 c2.start a1 a2, by rw [a1, ← hi]; exact c3, c4, c5⟩)
    · refine .inr (.inr ⟨Ξ, ?_, a3, a4, (a1 f hf ho low.2.1).le, a2 g hg hgo⟩)
      rcases i4 with h | h
      · have a := (h.trans low.1).trans (a1 f hf ho low.2.1).le
        unfold row at a; linarith
      · have a := (i1.trans i2).trans (a1 g hg hgo h.2.1).le
        unfold row at a; linarith
  have hNl := not_not.1 hNl
  have key : ∀ s : ℝ, 0 ≤ s → row (B - s - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c (t + 1) g).2 →
      Inv e w.1.col b (B - s) l f g (plc r α c (t + 1)) (tgt r α c (t + 1)) := fun s s0 h => by
    refine ⟨h, by rw [hx']; exact up, ?_, i4.imp (fun h => ?_) hG, ?_⟩
    · rw [hNf]; unfold row at i3 ⊢; linarith
    · rw [hNf]; unfold row at h ⊢; linarith
    · unfold Way
      rw [hx', hNf, hNl]
      exact i5.mono (by linarith) (by linarith)
  rcases mate_target hδ hF h0 D hW hl hfg hf ho hg hgo low I with h | ⟨h1, h2⟩
  · refine key _ (by linarith) ?_
    unfold row at h ⊢; linarith
  · refine key _ (by linarith) ?_
    rw [ite_eq_left h1]
    unfold row at h2 ⊢; linarith

/-- What ends the bounds below: the leader `l` is sunk to `f` or to `g`, or a last phase raises one of the two. -/
def Ends (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l f g : Fin w.1.n) (v : ℕ) : Prop :=
  (Sunk r α c b l f v ∨ Raised r α c f v) ∨ Sunk r α c b l g v ∨ Raised r α c g v

/-- **The state `Inv` on a run**: until an event `Ends` it stays, for `B` less `1/2` for each last phase that lowers `f` or `g`. -/
theorem inv_run {s : ℕ} {B : ℝ} (hl : Leads (plc r α c s) b l) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hg : Inner w.1.n (plc r α c s g).1) (hgo : Own b (plc r α c s g).1)
    (hin : offs b (plc r α c s l).1 ≤ 0) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (I : Inv e w.1.col b B l f g (plc r α c s) (tgt r α c s)) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u ∧ ¬ Ends r α c b l f g u) →
      (∀ u, s ≤ u → u ≤ t → ¬ (0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧ Low (plc r α c u) (tgt r α c u) f l) ∧
        ¬ (0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧ Low (plc r α c u) (tgt r α c u) g l)) →
      (Low (plc r α c t) (tgt r α c t) f l ∧ offs b (plc r α c t l).1 ≤ 0) ∧
        Inv e w.1.col b (B - (lows r α c f s t + lows r α c g s t : ℝ) / 2) l f g (plc r α c t) (tgt r α c t) := by
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _ _; simpa [lows] using ⟨⟨hlow, hin⟩, I⟩
  | succ t ht ih =>
    intro hE hO
    obtain ⟨⟨low, hin'⟩, I'⟩ := ih (fun u h1 h2 => hE u h1 (by omega)) fun u h1 h2 => hO u h1 (by omega)
    obtain ⟨hW, hS⟩ := hE t ht t.lt_succ_self
    unfold Ends at hS
    push Not at hS
    obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hS
    have hl' := SevenSpan.lead_same D.n5 (he s) (he t) hl
    have hf' := SevenSpan.inner_same D.n5 (he s) (he t) hf
    have hg' := SevenSpan.inner_same D.n5 (he s) (he t) hg
    have ho' : Own b (plc r α c t f).1 := by rw [col_of (he t) hf', ← col_of (he s) hf]; exact ho
    have hgo' : Own b (plc r α c t g).1 := by rw [col_of (he t) hg', ← col_of (he s) hg]; exact hgo
    refine ⟨SevenAfterPhase.low_step hδ D.adm D.n5 D.two hF h0 he hl' hf' ho' hin' low s1 s2 fun u h1 h2 => (hO u (ht.trans h1) h2).1, ?_⟩
    have a := inv_step hδ hF h0 D hW hl' hfg hf' ho' hg' hgo' low hin'
      (fun h => (SevenAfterPhase.low_step hδ D.adm D.n5 D.two hF h0 he hl' hg' hgo' hin' h s3 s4 fun u h1 h2 => (hO u (ht.trans h1) h2).2).1) s4 I'
    have cf : lows r α c f s (t + 1) = lows r α c f s t + if Lowered r α c f t then 1 else 0 := SevenAfterPhase.count_succ _ ht
    have cg : lows r α c g s (t + 1) = lows r α c g s t + if Lowered r α c g t then 1 else 0 := SevenAfterPhase.count_succ _ ht
    refine a.mono (le_of_eq ?_)
    rw [cf, cg]
    split_ifs <;> push_cast <;> ring

/-- **The floor of a new target** in the state `Inv`, even `n`: at most `κ - 1/2` below the last row under `B`. -/
theorem target_floor (ho2 : ¬ Odd w.1.n) {u : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c u) (hl : Leads (plc r α c u) b l)
    (hf : Inner w.1.n (plc r α c u f).1) (ho : Own b (plc r α c u f).1) (hg : Inner w.1.n (plc r α c u g).1)
    (hgo : Own b (plc r α c u g).1) (low : Low (plc r α c u) (tgt r α c u) f l)
    (I : Inv e w.1.col b B l f g (plc r α c u) (tgt r α c u)) {h : Fin w.1.n}
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    row (B - ((palette w.1.col).card - 1)) (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (u + 1) h).2 := by
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  have k1 : (1 : ℝ) ≤ (palette w.1.col).card := by
    exact_mod_cast le_trans (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
  obtain ⟨i1, -, -, i4, i5⟩ := I
  have hS := i5.side (by linarith)
  rcases i4 with h4 | h4
  · exact SevenAfterPhase.side_floor hδ D.adm D.n5 D.two hF h0 he ho2 hW hl hf ho low hS h4 hh hN
  · exact SevenAfterPhase.side_floor hδ D.adm D.n5 D.two hF h0 he ho2 hW hl hg hgo h4 hS i1 hh hN

/-- **The floor of all places when some follower takes a new target**, in the state `Inv`, even `n`: whatever the old targets were, every follower
stands at most `2 κ - 3/2` below the last row under `B`. -/
theorem places_floor (ho2 : ¬ Odd w.1.n) {u : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c u) (hl : Leads (plc r α c u) b l)
    (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c u f).1) (ho : Own b (plc r α c u f).1) (hg : Inner w.1.n (plc r α c u g).1)
    (hgo : Own b (plc r α c u g).1) (low : Low (plc r α c u) (tgt r α c u) f l)
    (I : Inv e w.1.col b B l f g (plc r α c u) (tgt r α c u)) {h : Fin w.1.n}
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) {j : Fin w.1.n} (hj : Inner w.1.n (plc r α c u j).1) :
    row (B - 2 * ((palette w.1.col).card - 1)) (palette w.1.col).card - 1 / 2 ≤ (plc r α c u j).2 := by
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  have hFr := p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF u u.zero_le
  have rk1 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette _ i)
  have rk2 : ∀ i, (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i => by exact_mod_cast rk_le _ _
  have k2 : (2 : ℝ) ≤ (palette w.1.col).card := by
    obtain ⟨i, j, hij⟩ := D.two
    exact_mod_cast Finset.one_lt_card.2 ⟨_, mem_palette w.1.col i, _, mem_palette w.1.col j, hij⟩
  obtain ⟨i1, i2, i3, -, i5⟩ := I
  have hS := i5.side (by linarith)
  have pf := i3.trans low.1
  have pg := i1.trans i2
  -- a follower that is being called
  have called : ∀ {Ξ : ℝ} {i}, Inner w.1.n (plc r α c u i).1 → Own b (plc r α c u i).1 → SevenSecondRound.Called w.1.col (plc r α c u) Ξ i →
      B - ((palette w.1.col).card - 1) ≤ Ξ := fun {Ξ i} hi hio h => by
    obtain ⟨-, -, b', l', hl', ho', hs⟩ := h
    have hx := col_of (he u) hi
    obtain rfl := SevenLowWide.own_one hl.1 h0 hl'.1 ⟨e i, (e i).isLt, hx⟩ hio ho'
    obtain rfl := SevenSpan.lead_one D.n5 (he u) hl hl'
    rw [hx] at hs
    exact hS.sig hl.1 h0 (hx ▸ hi.foll) (hx ▸ hio) (rk_pos (mem_palette _ i)) (rk_le _ _) hs
  obtain ⟨Ξ, h1 | h1⟩ := SevenSecondRound.level_run D.adm D.n5 ho2 D.two hFr hW hh hN
  · -- a signal under `Ξ`
    obtain ⟨-, hz, ⟨k, -, hk, hzk⟩, ⟨b', l', hl', hne⟩, hall⟩ := h1
    have lev : B - 2 * ((palette w.1.col).card - 1) - 1 / 3 ≤ Ξ := by
      by_cases hhf : h = f
      · subst hhf
        rcases hall g hfg hg with a | ⟨-, a⟩ | a
        · rw [a] at pg; unfold row at pg; linarith
        · rcases SevenAfterPhase.follower_new hδ D.adm D.n5 D.two hF h0 he hW hl hf ho hN with ⟨hA, -⟩ | ⟨Ξ', k', k1', k2', hs, -, -⟩
          · exact absurd (hA b' l' hl') hne
          · have hx := col_of (he u) hf
            have c1 := hS.sig hl.1 h0 (hx ▸ hf.foll) (hx ▸ ho) k1' k2' hs
            have c2 := SevenLowWide.sig_floor w.1.n (palette w.1.col).card k' b Ξ' ((e h : ℕ) - half w.1.n)
            rw [← hs] at c2
            linarith [(a b l hl).2]
        · linarith [called hg hgo a]
      · rcases hall f (Ne.symm hhf) hf with a | ⟨a, a'⟩ | a
        · rw [a] at pf; unfold row at pf; linarith [rk1 f]
        · linarith [(a' b l hl).2, low.2.1]
        · linarith [called hf ho a]
    have hk' : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast hk
    by_cases hjh : j = h
    · subst hjh
      unfold row at hzk ⊢; linarith
    · have := rk1 j
      have := rk2 j
      rcases hall j hjh hj with a | ⟨a, -⟩ | ⟨a, -⟩
      · rw [a]; unfold row; linarith
      · rw [a]; unfold row; linarith
      · unfold row at a ⊢; linarith
  · -- a last phase
    obtain ⟨-, -, hK⟩ := hN.look D.adm D.n5 D.two hFr
    have hz : tgt r α c (u + 1) h ≠ plc r α c u h := fun h' => hN (h'.trans (hN.look D.adm D.n5 D.two hFr).1.symm)
    obtain ⟨Ξ', k, -, hk, hall, hown, -⟩ := SevenAfterPhase.follower_phase (he u) hh hK hW h1.1 hz
    have lev : B - 2 * ((palette w.1.col).card - 1) - 1 / 4 ≤ Ξ' := by
      by_cases hhf : h = f
      · subst hhf
        have a := (abs_le.1 (hall g hfg hg)).2
        unfold row at a pg; linarith
      · have a := (abs_le.1 (hall f (Ne.symm hhf) hf)).2
        unfold row at a pf; linarith [rk1 f]
    have hk' : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast hk
    by_cases hjh : j = h
    · subst hjh
      have a := (abs_le.1 hown).1
      unfold row at a ⊢; linarith
    · have a := (abs_le.1 (hall j hjh hj)).1
      have := rk2 j
      unfold row at a ⊢; linarith

end runs

/-! ## The results, in runs from a frame -/

section floors

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b B : ℝ} {f g l h j : Fin w.1.n} {s t u v : ℕ}

/-- **After one epoch every old target is reached** (item (1) of task 7250), any `n`, in a run from a frame.  Let the times from `s` to `v` contain one
epoch.  Then at each later time a robot has taken a new target since `s`; or it rests at the target that it had at time `s`. -/
theorem old_used (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hE : r.EpochsBetween 1 s v) (hvt : v ≤ t) (j : Fin w.1.n) :
    (∃ u, s ≤ u ∧ u < t ∧ New r α c j u) ∨ (plc r α c t j = tgt r α c s j ∧ tgt r α c t j = tgt r α c s j) := by
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, h0⟩ := SevenReturns.stay_start hδ hr hn h2 hF
  have D : SevenSeen.Team r α c e := ⟨hr, hn, h2, fun t => SevenReturns.stay_run hr hn h2 h0 t t.zero_le⟩
  obtain ⟨v', ⟨-, hep⟩, hv⟩ := hE
  have hv : v' ≤ v := hv
  obtain ⟨a, a', a1, a2, a3, a4, -⟩ := hep j
  by_cases hN : ∃ u, s ≤ u ∧ u < t ∧ New r α c j u
  · exact .inl hN
  right
  push Not at hN
  have keep : ∀ q ≥ s, q ≤ t → tgt r α c q j = tgt r α c s j := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ q hq ih => exact fun h => (not_not.1 (hN q hq (by omega))).trans (ih (by omega))
  have ha := (D.look a4).1
  have hb := SevenSecondRound.rest_run hδ hr hn h2 hF0 ha t (by omega) fun u u1 u2 => hN u (by omega) u2
  have hc := ha.symm.trans (keep a a1 (by omega))
  exact ⟨hb.1.trans hc, hb.2.trans hc⟩

/-- The premises of the theorems below give the state `Inv` at the time `u` of a new target. -/
private theorem inv_at (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsu : s ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l) (hg : Inner w.1.n (plc r α c s g).1)
    (hgo : Own b (plc r α c s g).1) (hgd : (tgt r α c s g).2 ≤ (plc r α c s g).2)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2) (hfB : row B (palette w.1.col).card ≤ (tgt r α c s f).2)
    (hgB : row (B - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2)
    (hE : ∀ v, s ≤ v → v < u → ¬ Ends r α c b l f g v) (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    ∃ e, SevenSeen.Team r α c e ∧ ¬ Odd w.1.n ∧ Leads (plc r α c u) b l ∧ Inner w.1.n (plc r α c u f).1 ∧ Own b (plc r α c u f).1 ∧
      Inner w.1.n (plc r α c u g).1 ∧ Own b (plc r α c u g).1 ∧ Low (plc r α c u) (tgt r α c u) f l ∧
      Inv e w.1.col b (B - (lows r α c f s u + lows r α c g s u : ℝ) / 2) l f g (plc r α c u) (tgt r α c u) := by
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, hs⟩ := SevenReturns.stay_start hδ hr hn h2 hF
  have D : SevenSeen.Team r α c e := ⟨hr, hn, h2, fun t => SevenReturns.stay_run hr hn h2 hs t t.zero_le⟩
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  have hO := SevenRoundExits.not_out hδ hr hn h2 hF h0 hB hl hf hh hN
  have hO' := SevenRoundExits.not_out hδ hr hn h2 hF h0 hB hl hg hh hN
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette _ f)
  have r2 : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have I : Inv e w.1.col b B l f g (plc r α c s) (tgt r α c s) := by
    refine ⟨hgB, hgd, ?_, .inl ?_, .inl ⟨.inl (.inl hlB), hfB⟩⟩ <;> unfold row at hfB ⊢ <;> linarith
  obtain ⟨⟨low, -⟩, I'⟩ := inv_run hδ hF0 h0 D hl hfg hf ho hg hgo hin hlow I u hsu
    (fun v v1 v2 => ⟨(hB v (by omega)).2, hE v v1 v2⟩) fun v v1 v2 => ⟨hO v v1 v2, hO' v v1 v2⟩
  have hf' := SevenSpan.inner_same hn (he s) (he u) hf
  have hg' := SevenSpan.inner_same hn (he s) (he u) hg
  exact ⟨e, D, fun ho => h0 ((base_odd ho).1 hl.1), SevenSpan.lead_same hn (he s) (he u) hl, hf',
    by rw [col_of (he u) hf', ← col_of (he s) hf]; exact ho, hg', by rw [col_of (he u) hg', ← col_of (he s) hg]; exact hgo, low, I'⟩

/-- **The loss of the calls for a wrong rank is paid once** (item (2) of task 7250), even `n`, in a run from a frame, before the first clean state and
the first complete break.  At time `s` the follower `f` is low for the leader `l` of its own half, `l` is not outside and is with its place and its target
at or above `B`, and the target of `f` is not below the last row under `B`.  `g` is **any** other follower of this half, low or not; its target is not above
its place, and not below its row under `B - (κ - 1)`.  Then before `u` an event `Ends` has occurred; or the new target of any follower `h` at time `u` is
at most `κ - 1/2 + M/2` below the last row under `B`, where `M` counts the last phases that lowered `f` or `g`.  The number of calls of `f`, for its own or
for a larger rank, does not matter. -/
theorem mate_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsu : s ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l) (hg : Inner w.1.n (plc r α c s g).1)
    (hgo : Own b (plc r α c s g).1) (hgd : (tgt r α c s g).2 ≤ (plc r α c s g).2)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2) (hfB : row B (palette w.1.col).card ≤ (tgt r α c s f).2)
    (hgB : row (B - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    (∃ v, s ≤ v ∧ v < u ∧ Ends r α c b l f g v) ∨
      row B (palette w.1.col).card - ((palette w.1.col).card - 1 / 2 + (lows r α c f s u + lows r α c g s u : ℝ) / 2) ≤
        (tgt r α c (u + 1) h).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v < u ∧ Ends r α c b l f g v
  · exact .inl hE
  right
  obtain ⟨e, D, ho2, hl', hf', ho', hg', hgo', low, I⟩ := inv_at hδ hr hn h2 hF h0 hsu hB hl hin hfg hf ho hlow hg hgo hgd hlB hfB hgB
    (fun v v1 v2 h => hE ⟨v, v1, v2, h⟩) hh hN
  have a := target_floor hδ (SevenLevels.framed_run hr hn hF) h0 D ho2 (hB u u.lt_succ_self).2 hl' hf' ho' hg' hgo' low I hh hN
  unfold row at a ⊢; linarith

/-- **A new target shows that no follower stands deep**, whatever the old targets are; premises as in `mate_floor`.  When some follower `h` takes a new
target at time `u`, before an event `Ends`, every follower stands at most `2 κ - 3/2 + M/2` below the last row under `B`. -/
theorem place_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsu : s ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l) (hg : Inner w.1.n (plc r α c s g).1)
    (hgo : Own b (plc r α c s g).1) (hgd : (tgt r α c s g).2 ≤ (plc r α c s g).2)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2) (hfB : row B (palette w.1.col).card ≤ (tgt r α c s f).2)
    (hgB : row (B - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) (hj : Inner w.1.n (plc r α c u j).1) :
    (∃ v, s ≤ v ∧ v < u ∧ Ends r α c b l f g v) ∨
      row B (palette w.1.col).card - (2 * (palette w.1.col).card - 3 / 2 + (lows r α c f s u + lows r α c g s u : ℝ) / 2) ≤
        (plc r α c u j).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v < u ∧ Ends r α c b l f g v
  · exact .inl hE
  right
  obtain ⟨e, D, ho2, hl', hf', ho', hg', hgo', low, I⟩ := inv_at hδ hr hn h2 hF h0 hsu hB hl hin hfg hf ho hlow hg hgo hgd hlB hfB hgB
    (fun v v1 v2 h => hE ⟨v, v1, v2, h⟩) hh hN
  have a := places_floor hδ (SevenLevels.framed_run hr hn hF) h0 D ho2 (hB u u.lt_succ_self).2 hl' hfg hf' ho' hg' hgo' low I hh hN hj
  unfold row at a ⊢; linarith

theorem lows_mono (i : Fin w.1.n) (h : t ≤ u) : lows r α c i s t ≤ lows r α c i s u :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl h))

/-- **One epoch after `s` the floor holds for all targets** (item (1) of task 7250), premises as in `mate_floor`.  Let the times from `s` to `v` contain one
epoch, let `v ≤ t ≤ u`, and let some follower `h` take a new target at time `u`.  Then before `u` an event `Ends` has occurred; or at time `t` the target
of **every** follower, new or older than `s`, is at most `2 κ - 3/2 + M/2` below the last row under `B`.  In other words: if a target older than `s` is deeper
than this, then from one epoch after `s` on no follower takes a new target before an event `Ends`. -/
theorem old_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hE1 : r.EpochsBetween 1 s v) (hvt : v ≤ t) (htu : t ≤ u)
    (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l) (hg : Inner w.1.n (plc r α c s g).1)
    (hgo : Own b (plc r α c s g).1) (hgd : (tgt r α c s g).2 ≤ (plc r α c s g).2)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2) (hfB : row B (palette w.1.col).card ≤ (tgt r α c s f).2)
    (hgB : row (B - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) (hj : Inner w.1.n (plc r α c s j).1) :
    (∃ v, s ≤ v ∧ v < u ∧ Ends r α c b l f g v) ∨
      row B (palette w.1.col).card - (2 * (palette w.1.col).card - 3 / 2 + (lows r α c f s u + lows r α c g s u : ℝ) / 2) ≤
        (tgt r α c t j).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v < u ∧ Ends r α c b l f g v
  · exact .inl hE
  right
  have hsv : s ≤ v := epochs_le hE1
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 (SevenLevels.framed_run hr hn hF)
  have at_ : ∀ q, Inner w.1.n (plc r α c q j).1 := fun q => SevenSpan.inner_same hn (he s) (he q) hj
  have k1 : (1 : ℝ) ≤ (palette w.1.col).card := by
    exact_mod_cast le_trans (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
  have mono : ∀ {q}, q ≤ u → (lows r α c f s q + lows r α c g s q : ℝ) ≤ lows r α c f s u + lows r α c g s u := fun {q} hq => by
    have a : (lows r α c f s q : ℝ) ≤ lows r α c f s u := by exact_mod_cast lows_mono f hq
    have b : (lows r α c g s q : ℝ) ≤ lows r α c g s u := by exact_mod_cast lows_mono g hq
    linarith
  have hB' : ∀ {q}, q ≤ u → SevenLevels.Before r α c (q + 1) := fun hq p hp => hB p (by omega)
  have noE : ∀ {q}, q ≤ u → ¬ ∃ v, s ≤ v ∧ v < q ∧ Ends r α c b l f g v := fun hq ⟨v, v1, v2, h⟩ => hE ⟨v, v1, by omega, h⟩
  -- the place of `j` when a follower takes a new target
  have place : ∀ {q} {i : Fin w.1.n}, s ≤ q → q ≤ u → Inner w.1.n (plc r α c q i).1 → New r α c i q →
      row B (palette w.1.col).card - (2 * (palette w.1.col).card - 3 / 2 + (lows r α c f s u + lows r α c g s u : ℝ) / 2) ≤
        (plc r α c q j).2 := fun {q i} h1 h2' hi hNi => by
    have a := (place_floor hδ hr hn h2 hF h0 h1 (hB' h2') hl hin hfg hf ho hlow hg hgo hgd hlB hfB hgB hi hNi (at_ q)).resolve_left (noE h2')
    linarith [mono h2']
  by_cases hT : ∃ q, s ≤ q ∧ q < t ∧ New r α c j q
  · -- a target taken since `s`
    obtain ⟨q, hq, hq2, hNq⟩ := hT
    have new : ∀ p, s ≤ p → p < t → New r α c j p → row B (palette w.1.col).card -
        (2 * (palette w.1.col).card - 3 / 2 + (lows r α c f s u + lows r α c g s u : ℝ) / 2) ≤ (tgt r α c (p + 1) j).2 := fun p p1 p2 hNp => by
      have a := (mate_floor hδ hr hn h2 hF h0 p1 (hB' (by omega)) hl hin hfg hf ho hlow hg hgo hgd hlB hfB hgB (at_ p) hNp).resolve_left
        (noE (by omega))
      linarith [mono (q := p) (by omega)]
    rcases SevenSecondRound.old_or (r := r) (α := α) (c := c) (g := j) (s := q + 1) t hq2 fun p p1 p2 h => new p (by omega) p2 h with h | h
    · rw [h]; exact new q hq hq2 hNq
    · exact h
  -- a target older than `s`: `j` rests there until it takes a new one
  have old := (old_used hδ hr hn h2 hF hE1 hvt j).resolve_left hT
  rw [old.2, ← old.1]
  have rest := SevenSecondRound.rest_run hδ hr hn h2 (SevenLevels.framed_run hr hn hF) (old.2.trans old.1.symm)
  by_cases hU : ∃ q, t ≤ q ∧ q < u ∧ New r α c j q
  · obtain ⟨q1, q2, hNq⟩ := Nat.find_spec hU
    rw [← (rest _ q1 fun p p1 p2 hp => Nat.find_min hU p2 ⟨p1, by omega, hp⟩).1]
    exact place (by omega) q2.le (at_ _) hNq
  · push Not at hU
    rw [← (rest u htu hU).1]
    exact place (by omega) le_rfl hh hN

end floors

end SevenOldTargets

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
