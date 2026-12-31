module

public import MobilityMatters.Survey.Separation.Async.SevenColumnHeight

@[expose] public section

/-!
# Seventh revision for `separation/async`: after a far call the start ends (odd `n ≥ 7`)

Hub task 7244.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey
row is booked.

**`SevenColumnFixed.ColumnFixed` stays open**: the first phase is not bounded here, and a view of the final phase ends the statements.

The setting of the theorems about runs is that of `SevenColumnHeight`: odd `n ≥ 7`, two or more colours, every admitted run (`EAdmitted`) in a
frame (`Framed`), from a dropped row `ρ` (`Dropped`, time `s`), the size bound `2 α half n ≤ width + 2 height`.  A follower at distance 3 or more
from the middle column is called at time `a` (`FarCall`).  Up to this call (`far_call_ends`), or up to the leader's look at time `b` (`way_ends`),
no break is complete and no robot has a view of the final phase (`Open`): these are **hypotheses about the run**.  After it nothing is assumed;
a later view of the final phase (`FinX`) is an outcome.  No example run that meets all hypotheses is given.  Heights are in units of the spacing.

| source | Lean | status |
|---|---|---|
| ours, item 3 of the list of task 7232: after a look without a good view the break is settled near the row within `91` times `epochs` epochs, also with no follower left at the height; or a view of the final phase occurs while the leader is still on the middle column | `SevenHeightBreak.way_ends` | PROVED for odd `n ≥ 7` (hypotheses: `Framed`, `Dropped`, `FarCall`, `Open` up to the look, size bound) |
| ours, items 3 and 4 of that list: after a far call the start is over near the row within `93` times `epochs` epochs, or a view of the final phase occurs | `SevenHeightBreak.far_call_ends` | PROVED for odd `n ≥ 7` (hypotheses: `Framed`, `Dropped`, `FarCall`, `Open` up to the call, size bound) |
| ours: from a state `Away` to a settled break in `3 N + 1` epochs, `3 κ + 3 ≤ N min (δ/α) (1/10)` | `SevenHeightBreak.away_ends` | PROVED (the same alternative as in `way_ends`) |
| ours: from the second phase the start is over near the row in `3 N + 3` epochs | `SevenHeightBreak.second_ends` | PROVED (or a view of the final phase) |
| ours: a break in which no view lets a robot act on rule C ends in `2 N + 1` epochs, for odd `n ≥ 5` | `SevenHeightBreak.still_ends` | PROVED (as a contradiction with a break that never completes) |
| ours, on pp. 187-188: `2/5` or more off the middle column no view is sound, at any height | `SevenHeightBreak.lane_dark` | PROVED for odd `n ≥ 5` (the break is not complete) |
| ours: one event keeps the leader on its way; its look brings it out by `δ/α`, or to `2/5` | `SevenHeightBreak.away_next`, `away_look` | PROVED (on the middle column only without a view of the final phase) |
| ours: in the second phase in order a look of a follower leaves it no old target (`tidy_look`), and events keep this (`tidy_next`, while not `Away`) | `SevenHeightBreak.tidy_look`, `tidy_next`, `tidy_order` | PROVED (no complete break, no view of the final phase) |
| ours: from a dropped row on, no target of a follower is below `ρ - κ - 3/5` | `SevenHeightBreak.floor_next`, `run_stage` | PROVED (while `Open`) |
| ours: a bound on the number of returns in the first phase, item 5 of that list | | NOT STATED, not proved |
| ours, task 7208: from a dropped row and a state `Rest`, over near the row, or `Gone`, or `Fixed` | `SevenColumnFixed.ColumnFixed` | **OPEN**, not used here |

## The proof

* **The way out** (`Away`).  After the first look without a good view one follower spoils all good views (`SevenColumnHeight`), and `±2` are on
  their rows, more than `3/4` below the leader.  So the leader goes straight outwards on one height, by at least `δ/α` with each look.
* **The way down** (`still_ends`).  A sound view has the leader at most `1/3` off the middle column.  So from `2/5` on no view is sound, at any
  height, and no high follower is needed: the followers rest after one epoch, the leader comes `2 κ + 2` below the lowest one and goes to
  `2/5`.  The way is bounded, since no target of a follower is below `ρ - κ - 3/5`.  The count is that of `SevenColumnFixed.out_ends`.
* **The second phase in order** (`second_ends`).  In one epoch each follower looks.  Then each pending target is that of the signal at which the
  leader rests (`Tidy`): old targets have been carried out, also those next to the middle below their rows.  At its next look the
  leader has a good view, and the state is a service in order; or it has none, and it goes away.

## The search that came first

Random runs from dropped rows, in one of seven batches with planted deep targets next to the middle (own transcription; equality by images modulo a
61-bit prime and by long doubles; `n = 7, 9, 11`, least moves `1/10` to `1/50`): 736 runs with a look without a good view after a far call, 314 of
them with no follower left at the height.  All breaks were settled, but for 12 runs that were cut off.  Control: with followers that sink
towards a leader on the lane, as in the sixth revision, the program shows the descent.  The runs are a random sample, and no return
before a far call was met, so the search says nothing about the first phase.  `SevenPhi.bad_run` is a run for even `n` and was not tried.
The theorems do not use the search.

## What is left (a flat list)

1. **The first phase**, before a far call: the number of returns of the leader is not bounded, only the fall of the height (`1/10`).
2. **A view of the final phase** (`FinX`), before the far call or after it: nothing is proved about what follows.
3. `ColumnFixed` for odd `n ≥ 7` needs 1 and 2.
4. `n = 5` (no followers `±3`) and even `n`: nothing is proved here but `lane_dark` and `still_ends` for `n = 5`.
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

namespace SevenHeightBreak

open SevenColumnHeight

section abstract

/-! ## The second phase, without the ring -/

variable {F : Type} {κ : ℕ} {G : Geo F κ} {ρ Z Ξ Ξ' : ℝ} {X Y Y' : F → ℝ} {p q : ℝ × ℝ} {i : F} {k : ℕ}

/-- **The heights in the second phase**: the followers `±2` are on their rows under `Z`, those next to the middle are not above
their rows; no target is below `ρ - κ - 3/5`. -/
structure Sec (G : Geo F κ) (ρ Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop where
  base : G.Base ρ Z X Y p q
  floor : ∀ f, ρ - κ - 3 / 5 ≤ Y f
  two : ∀ f, |G.u f| = 2 → X f = G.ro Z f
  one : ∀ f, |G.u f| = 1 → X f ≤ G.ro Z f

/-- The leader of a lost state moves away from the middle column, or it stays. -/
theorem lost_side (h : G.Lost ρ Z X Y p q) : 0 ≤ p.1 * q.1 := by
  obtain ⟨_, _, t, ht, h⟩ := h
  have e : p.1 * q.1 = (t * p.1) * (t * q.1) := by rcases ht with rfl | rfl <;> ring
  rw [e]
  rcases h with ⟨o1, o2⟩ | ⟨⟨o1, o2⟩, -⟩ <;> exact mul_nonneg (by linarith) (by linarith)

/-- A call in a lost state is a call under `Z`. -/
theorem lost_call_fixed (hB : G.Base ρ Z X Y p q) (h2 : ∀ f, |G.u f| = 2 → X f = G.ro Z f) (h : G.Lost ρ Z X Y p q)
    (hC : G.Call X Y' p i Ξ k) : Ξ = Z := by
  obtain ⟨_, _, t, ht, h⟩ := h
  obtain ⟨r1, r2⟩ := hC.rank
  obtain ⟨-, -, -, b4⟩ := hC.sig.box r1 r2 zero_le_one le_rfl
  rcases h with ⟨h, -⟩ | ⟨-, -, o3, -⟩
  · have := abs_side ht (by linarith : 0 ≤ t * p.1); linarith
  · exact hC.fixed h2 (by linarith [hB.high])

/-- **The height of a call is at most `1/10` below the row**, in both phases. -/
theorem call_low (hB : G.Base ρ Z X Y p q) (h : G.One ρ Z X Y p q ∨ G.Two ρ Z X Y p q) (hC : G.Call X Y' p i Ξ k)
    (hS : G.Snd X p (some i) Ξ') : ρ - 1 / 10 ≤ Ξ := by
  rcases h with h | ⟨h2, -, h | h⟩
  · obtain ⟨-, ⟨f₀, -, f3, e0⟩, -⟩ := hC.read hS (hB.high3 h.1) hB.hp
    exact e0 ▸ hB.high3 h.1 f₀ f3
  · rw [hC.fixed h2 (by linarith [(h.high hB).1, hB.high])]; exact hB.low
  · rw [lost_call_fixed hB h2 h hC]; exact hB.low

theorem call_floor (hC : G.Call X Y' p i Ξ k) (h : ρ - 1 / 10 ≤ Ξ) : ρ - κ - 3 / 5 ≤ Y' i := by
  have a := hC.tgt.1
  have b : (k : ℝ) ≤ κ := by exact_mod_cast hC.rank.2
  unfold row at a; linarith

end abstract

open Settle (Cells same_lead same_inner inner_at inner_or lead_one lead_ex lead_iff inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd)
open SevenRow (Mode Close offs_mid abs_mix side_mix toward_side)
open SevenRowRest (leader_breaks image_places mode_step mode_mono)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View view_lead sound_facts Lit)
open Six.Service (InOrder)

section units

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l : Fin n} {col : Fin n → Fin m} {ρ Z Ξ q σ : ℝ}

/-- **The leader goes away**: a state after a look without a good view in the second phase.  One follower spoils every good view of
the leader, and off the middle column the leader breaks. -/
def Away (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hle : ((e l : ℕ) : ℝ) = half n) (ρ Z : ℝ) (x y : Fin n → ℝ × ℝ) : Prop :=
  Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) ∧
  (geo ho hn col hle).Lost ρ Z (hts l x) (hts l y) (x l) (y l) ∧ (x l).2 ≤ ρ ∧ ((x l).1 ≠ 0 → SevenColumnFixed.Down (palette col).card x y ρ l)

theorem sec_foll (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hl : Leads x 0 l)
    (h : Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l)) (f : Fin n) (hf : Inner n (x f).1) :
    ρ - (palette col).card - 3 / 5 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ ρ := by
  have hne : f ≠ l := fun e' => hf 0 hl.1 (e' ▸ hl.2)
  exact ⟨h.floor ⟨f, hne⟩, h.base.yx ⟨f, hne⟩, (h.base.xZ ⟨f, hne⟩).trans h.base.high⟩

/-- A leader that goes outwards near the height `Z` breaks: the followers `±2` are low. -/
theorem down_flat (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (h : Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l)) {t : ℝ} (ht : t = 1 ∨ t = -1) (o1 : 0 ≤ t * (x l).1)
    (o2 : t * (x l).1 ≤ t * (y l).1) (o3 : (y l).2 = (x l).2) (o4 : ρ - 9 / 20 ≤ (x l).2) (hρ : (x l).2 ≤ ρ) (h0 : (x l).1 ≠ 0) :
    SevenColumnFixed.Down (palette col).card x y ρ l := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨g, -, hg⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 2 (.inr (.inl rfl))
  have a : (x g.1).2 = _ := h.two g hg
  have b := (geo ho hn col hle).ro_le (Z := Z) g
  have hs : (x l).1 * (y l).1 = (t * (x l).1) * (t * (y l).1) := by rcases ht with rfl | rfl <;> ring
  refine ⟨hl, h0, hρ, ⟨by linarith, by linarith⟩, .inr (.inl ⟨o3, ?_, ?_, g.1, (inner_ne ho (by omega) hc hl).2 g.2, ?_⟩),
    sec_foll ho hn hle hl h⟩
  · rw [hs]; exact mul_nonneg o1 (o1.trans o2)
  · rw [abs_side ht o1, abs_side ht (o1.trans o2)]; exact o2
  · linarith [h.base.high]

/-- A lost state with the leader less than `2/5` off the middle column. -/
theorem away_of_near (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (h : Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l))
    (hL : (geo ho hn col hle).Lost ρ Z (hts l x) (hts l y) (x l) (y l)) (h4 : |(x l).1| < 2 / 5) (hρ : (x l).2 ≤ ρ) :
    Away ho hn col hle ρ Z x y := by
  refine ⟨h, hL, hρ, fun h0 => ?_⟩
  obtain ⟨_, _, t, ht, ⟨o1, -⟩ | ⟨⟨o1, o2⟩, o3, o4, -⟩⟩ := hL
  · rw [abs_side ht (by linarith)] at h4; linarith
  · exact down_flat ho hn hle hc hl h ht o1 o2 o3 o4 hρ h0

/-- **No good view while the leader goes away**; off the middle column a view of the final phase is no exception. -/
theorem away_views (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hF : (x l).1 = 0 → ¬ FinX col x) (h : Away ho hn col hle ρ Z x y) : ¬ SevenSideEnds.Views col x l := by
  have h5 : 5 ≤ n := by omega
  obtain ⟨hs, hL, -, -⟩ := h
  have hB := hs.base.sink (z := x l) hs.base.low le_rfl hs.base.xZ hs.base.hp
  have hL' := hL.still
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  rintro (⟨H, hH⟩ | ⟨c, hcK, hS⟩)
  · obtain ⟨c1, c2, -⟩ := (homeAt_iff (image_places x)).1 hH
    obtain ⟨⟨c3, c4⟩, c5⟩ := c2 0 l hl
    rw [offs_mid] at c3 c4 c5
    refine Geo.Two.no_home (z := x l) hB ⟨hs.two, hs.one, .inr hL'⟩
      ⟨fun f => c1 f.1 (inn f), c4, c5, by rw [show (x l).2 = _ from c5]; linarith, le_rfl⟩ fun hp => ?_
    by_contra hcon
    push Not at hcon
    refine hW ⟨(x l).2, fun b' l' hl' => ?_, fun f hf => hcon ⟨f, (inner_ne ho h5 hc hl).1 hf⟩⟩
    obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one h5 hc hl' hl, offs_mid]; exact ⟨hp, rfl⟩
  · suffices hs' : ∃ Ξ, (geo ho hn col hle).Sees (hts l x) (x l) (x l) Ξ by
      obtain ⟨Ξ, h⟩ := hs'
      exact hL'.no_look hB hs.two h
    by_cases l0 : (x l).1 = 0
    · obtain ⟨-, Ξ, hSn⟩ := sound_snd ho hn hle hc hl (hF l0) (view_lead _ l hcK) hS (v := none) fun f _ => f.2
      refine ⟨Ξ, fun f => ?_, ?_⟩
      · obtain ⟨k, -, k1, k2⟩ := hSn.valid f
        obtain rfl := k1 (by simp)
        exact k2
      · obtain ⟨f, k, s, -, k1, hs, hr, hr'⟩ := hSn.ray
        obtain rfl := k1 (by simp)
        exact ⟨f, s, s, hs, hs, hr, hr, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _),
          fun h g hg => hr' (h.elim id id) g hg (by simp)⟩
    · obtain ⟨-, Ξ, -, h | ⟨h, f, hf, c', ⟨-, hc'⟩, s, s0, s1, hr, hclear⟩⟩ := sound_facts ho h5 hc hl l0 (view_lead x l hcK) hS
      · exfalso
        have all : ∀ f : Team' l, hts l x f = (geo ho hn col hle).ro Ξ f := fun f => by
          obtain ⟨c', ⟨-, h1⟩, h3⟩ := h f.1 (inn f)
          obtain rfl := h1 f.2
          exact h3
        obtain ⟨g, -, hg⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 2 (.inr (.inl rfl))
        have e1 : Ξ = Z := by
          have := (all g).symm.trans (hs.two g hg)
          unfold Geo.ro row at this; linarith
        subst e1
        obtain ⟨a, hb, -⟩ := hL
        exact (hb.not_good (hs.base.yx a)).2 (all a)
      · have hfl : f ≠ l := (inner_ne ho h5 hc hl).1 hf
        obtain rfl := hc' hfl
        have rf := (geo ho hn col hle).rank ⟨f, hfl⟩
        have hr := (ray_iff ho hn col hle hc ⟨f, hfl⟩ hf rf.1 rf.2).1 hr
        refine ⟨Ξ, fun g => ?_, ⟨f, hfl⟩, s, s, ⟨s0.le, s1⟩, ⟨s0.le, s1⟩, hr, hr, fun h => absurd h (lt_irrefl _),
          fun h => absurd h (lt_irrefl _), fun _ g hg => hclear g.1 (inn g) ?_ g.2⟩
        · obtain ⟨c', ⟨-, h1⟩, h3⟩ := h g.1 (inn g)
          obtain rfl := h1 g.2
          have rg := (geo ho hn col hle).rank g
          exact h3.imp id (Or.imp id fun ⟨a, b, d⟩ => ⟨a, b, (sig_iff ho hn col hle hc g (inn g) rg.1 rg.2).1 d⟩)
        · rw [inner_at h5 hc (inn g), inner_at h5 hc hf]; exact hg

/-- **What a look of a follower gives while the leader goes away**: it stays, or it is called. -/
theorem away_foll (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hF : (x l).1 = 0 → ¬ FinX col x) (hq : 0 ≤ q) {Q : GridView m} {t : ℝ × ℝ} (i : Team' l)
    (hQ : Sight (lower (x i.1).2 x) col i.1 Q) (hs : GridStep σ n (palette col) Q (x i.1).1 t)
    (hT : SevenOver.Toward q (x i.1) (y' i.1) t) : (y' i.1).2 = (x i.1).2 ∨
      ∃ Ξ k, (geo ho hn col hle).Call (hts l x) (hts l y') (x l) i Ξ k := by
  have h5 : 5 ≤ n := by omega
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  by_cases l0 : (x l).1 = 0
  · exact (foll_event ho hn hle hc hl hW (hF l0) hq i hQ hs hT).imp id fun ⟨Ξ, k, _, h, _⟩ => ⟨Ξ, k, h⟩
  · refine (SevenColumnFixed.foll_look hq ho h5 hc hl l0 hW hQ hs hT (inn i)).imp id fun ⟨⟨Ξ, k, hk, h1, ⟨_, h3, h4⟩, h6⟩, _⟩ => ?_
    exact ⟨Ξ, k, hk, (sig_iff ho hn col hle hc i (inn i) hk.1 hk.2).1 h1, ⟨h3, h4⟩, fun g hg => h6 g.1 (fun h => hg (Subtype.ext h)) (inn g)⟩

/-- **One event keeps the leader on its way**, off the middle column with no hypothesis on the final phase. -/
theorem away_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hc' : Cells x' e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hF : (x l).1 = 0 → ¬ FinX col x) (hq : 0 ≤ q) (h : Away ho hn col hle ρ Z x y)
    (hE : Evt col q x y x' y') : Away ho hn col hle ρ Z x' y' := by
  have h5 : 5 ≤ n := by omega
  have hno := away_views ho hn hle hc hl hW hF h
  obtain ⟨hs, hL, hρ, hD⟩ := h
  have hI : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l) := ⟨hs.base, .inr ⟨hs.two, hs.one, .inr hL⟩⟩
  have hl' : Leads x' 0 l := same_lead h5 hc hc' hl
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact ⟨hs, hL, hρ, hD⟩
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
      have hM : Mix (x i) (y' i) (x' i) β := ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩
      have hs' : Sec (geo ho hn col hle) ρ Z (hts i x') (hts i y') (x' i) (y' i) := by
        rw [e1]; exact ⟨(hI.go hM b0 b1).1, hs.floor, hs.two, hs.one⟩
      have hL' : (geo ho hn col hle).Lost ρ Z (hts i x') (hts i y') (x' i) (y' i) := by rw [e1]; exact hL.go hM b0 b1
      by_cases l0 : (x i).1 = 0
      · obtain ⟨_, _, t, ht, ⟨o1, -⟩ | ⟨⟨o1, o2⟩, o3, o4, -⟩⟩ := hL
        · rw [l0, mul_zero] at o1; norm_num at o1
        · have e2 : (x' i).2 = (x i).2 := by rw [hM.2, o3]; ring
          refine ⟨hs', hL', by rw [e2]; exact hρ, fun h0 => down_flat ho hn hle hc' hl' hs' ht ?_ ?_ (by rw [e2, o3]) (by rw [e2]; exact o4)
            (by rw [e2]; exact hρ) h0⟩
          · exact hM.low b0 b1 o1 (o1.trans o2)
          · have := mix_high b0 b1 o2 (le_refl (t * (y' i).1))
            rw [hM.1]; linarith
      · have D := hD l0
        obtain ⟨M, pos, ⟨k1, k2⟩, -⟩ := mode_step b0 b1 hi D.off D.mode
        refine ⟨hs', hL', k1.trans hρ, fun h0 => ⟨hl', h0, k1.trans hρ, ⟨D.deep.2.trans k2, D.deep.2⟩, mode_mono M fun f hf _ => ?_,
          sec_foll ho hn hle hl' hs'⟩⟩
        exact ⟨same_inner h5 hc hc' hf, by rw [hne f fun e' => hf 0 hl.1 (e' ▸ hl.2)]⟩
    · have e1 : x' l = x l := hne l (Ne.symm hil)
      have key : ∀ f : Team' l, hts l x' f ≤ hts l x f ∧ hts l y' f ≤ hts l x' f := fun f =>
        SevenColumnFixed.move_foll (hs.base.yx f) b0 b1 hi hne
      obtain ⟨a, -, b⟩ := hI.fall (fun f => (key f).1) fun f => (key f).2
      have b := b ⟨hs.two, hs.one, .inr hL⟩
      have hL' := hL.fall fun f => (key f).1
      rw [← e1] at a hL'
      have hs' : Sec (geo ho hn col hle) ρ Z (hts l x') (hts l y') (x' l) (y' l) := ⟨a, hs.floor, b.1, b.2.1⟩
      refine ⟨hs', hL', by rw [e1]; exact hρ, fun h0 => ?_⟩
      rw [e1] at h0
      have D := hD h0
      refine ⟨hl', by rw [e1]; exact h0, by rw [e1]; exact hρ, by rw [e1]; exact D.deep, by
        rw [e1]; exact mode_mono D.mode fun f hf _ => ⟨same_inner h5 hc hc' hf, (key ⟨f, (inner_ne ho h5 hc hl).1 hf⟩).1⟩,
        sec_foll ho hn hle hl' hs'⟩
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
      have hK := lead_breaks ho h5 hc hW hQ (leader_breaks ho hW hQ hst hl (fun h => hno (.inl h)) fun h => hno (.inr h)) hl hT
      have hB := hs.base.sink (z := x' i) hs.base.low le_rfl hs.base.xZ hs.base.hp
      have hs' : Sec (geo ho hn col hle) ρ Z (hts i x') (hts i y') (x' i) (y' i) := by
        rw [e1]; exact ⟨hs.base.sink hs.base.low le_rfl hs.base.xZ (hK.le.trans hs.base.hp), hs.floor, hs.two, hs.one⟩
      refine ⟨hs', by rw [e1]; exact hL.still.brk hB hs.two hK, hρ, fun h0 => ?_⟩
      have D := hD h0
      obtain ⟨m1, m2, -⟩ := SevenColumnFixed.lead_look hq ho h5 hc D hW hQ hst hT hno
      exact ⟨hl, h0, hρ, ⟨D.deep.1, m2⟩, m1, sec_foll ho hn hle hl hs'⟩
    · have hj : ∀ j : Team' l, j ≠ ⟨i, hil⟩ → hts l y' j = hts l y j := fun j hj => by
        unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]
      have e2 : y' l = y l := hne l (Ne.symm hil)
      have fin : Sec (geo ho hn col hle) ρ Z (hts l x') (hts l y') (x' l) (y' l) →
          (geo ho hn col hle).Lost ρ Z (hts l x') (hts l y') (x' l) (y' l) → Away ho hn col hle ρ Z x' y' := fun a b => by
        refine ⟨a, b, hρ, fun h0 => ?_⟩
        have D := hD h0
        exact ⟨hl, h0, hρ, by rw [e2]; exact D.deep, by rw [e2]; exact D.mode, sec_foll ho hn hle hl a⟩
      rcases away_foll (col := col) (y' := y') ho hn hle hc hl hW hF hq ⟨i, hil⟩ hQ hst hT with hk | ⟨Ξ, k, hC⟩
      · have e1 : hts l y' = hts l y := funext fun j => by
          by_cases hji : j = ⟨i, hil⟩
          · rw [hji]; show (y' i).2 = (y i).2; rw [hk, hy]
          · exact hj j hji
        refine fin ?_ ?_ <;> rw [e1, e2]
        · exact hs
        · exact hL
      · obtain ⟨a, b⟩ := hL.call hs.base hs.two hj hC
        have hΞ := lost_call_fixed hs.base hs.two hL hC
        refine fin ⟨by rw [e2]; exact a, fun f => ?_, hs.two, hs.one⟩ (by rw [e2]; exact b)
        by_cases hf : f = ⟨i, hil⟩
        · rw [hf]; exact call_floor hC (by rw [hΞ]; exact hs.base.low)
        · rw [hj f hf]; exact hs.floor f

/-- **A look of the leader on its way** brings its target out to `2/5` or farther out by `q`.  `σ` is the sign of the coordinate system. -/
theorem away_look (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hF : (x l).1 = 0 → ¬ FinX col x) (hq : 0 ≤ q) (h : Away ho hn col hle ρ Z x y) (hσ : σ = 1 ∨ σ = -1)
    {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q) (hst : GridStep σ n (palette col) Q (x l).1 s)
    (hT : SevenOver.Toward q (x l) (y' l) s) : 2 / 5 - |(y' l).1| ≤ max 0 (2 / 5 - |(x l).1| - q) := by
  have h5 : 5 ≤ n := by omega
  have hno := away_views ho hn hle hc hl hW hF h
  have hb := leader_breaks ho hW hQ hst hl (fun h => hno (.inl h)) fun h => hno (.inr h)
  have hK := lead_breaks ho h5 hc hW hQ hb hl hT
  obtain ⟨hs, hL, hρ, -⟩ := h
  obtain ⟨_, _, t, ht, hL⟩ := hL
  by_cases h4 : 2 / 5 ≤ |(x l).1|
  · have h0 : 0 ≤ t * (x l).1 := by rcases hL with ⟨o, -⟩ | ⟨⟨o, -⟩, -⟩ <;> linarith
    rw [abs_side ht h0] at h4
    have a := hK.keep ht (by norm_num) le_rfl h4
    refine le_max_of_le_left ?_
    rw [abs_side ht (by linarith)]; linarith
  push Not at h4
  obtain ⟨⟨o1, o2⟩, o3, o4, -⟩ := hL.resolve_left fun ⟨o, _⟩ => by rw [abs_side ht (by linarith)] at h4; linarith
  obtain ⟨g, -, hg⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 2 (.inr (.inl rfl))
  have a : (x g.1).2 = _ := hs.two g hg
  have b := (geo ho hn col hle).ro_le (Z := Z) g
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hh := hs.base.high
  obtain ⟨w, ⟨-, hmin⟩, hB⟩ := hb
  have hw : w ≤ (x g.1).2 - (x l).2 :=
    hmin _ (SevenColumnFirst.tidy_mem ho hQ ((inner_ne ho h5 hc hl).2 g.2) g.2) (SevenSideEnds.foll_of ((inner_ne ho h5 hc hl).2 g.2))
  have out : 0 ≤ (x l).1 * (0 + outward σ 0 (x l).1 / 2) ∧ |0 + outward σ 0 (x l).1 / 2| = 1 / 2 := by
    by_cases hu : (x l).1 = 0
    · have : outward σ 0 (x l).1 = σ := by unfold outward; rw [ite_eq_left rfl, ite_eq_left hu]
      rw [this, hu, zero_mul]
      refine ⟨le_rfl, ?_⟩
      rcases hσ with rfl | rfl <;> norm_num [abs_of_nonneg, abs_of_nonpos]
    · have := SevenRow.out_place (σ := σ) (r := 1 / 2) hu (by norm_num)
      rwa [← div_eq_mul_one_div] at this
  unfold BreakAt at hB
  rw [offs_mid] at hB
  rcases hB with ⟨h0, -⟩ | ⟨-, ⟨h3, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h6, -⟩⟩⟩
  · exact absurd h0 h4.ne
  · linarith
  · obtain ⟨-, -, g3, -⟩ := toward_side hq hT out.1 out.2
    obtain ⟨-, -, g4⟩ := g3 (by linarith)
    rcases le_max_iff.1 g4 with g4 | g4
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  · exact absurd ⟨h4, by linarith⟩ h6

end units

section abstract

/-! ## The second phase while the leader has good views -/

variable {F : Type} {κ : ℕ} {G : Geo F κ} {ρ Z Ξ β : ℝ} {X Y Y' : F → ℝ} {p q p' z : ℝ × ℝ} {i f : F} {k : ℕ}

/-- **The target of the follower `f` is no old one**: `f` rests, or the leader rests at the signal point for `f` and its right row under `Z`,
and the target is not below this row. -/
def Tidy (G : Geo F κ) (Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) (f : F) : Prop :=
  Y f = X f ∨ G.Ray p Z f (G.r f) 1 ∧ G.Ray q Z f (G.r f) 1 ∧ G.ro Z f ≤ Y f

theorem tidy_call (hs : Sec G ρ Z X Y p q) (h : G.Good Z X Y p q) (hC : G.Call X Y' p i Ξ k) : Tidy G Z X Y' p q i := by
  obtain ⟨r1, r2⟩ := hC.rank
  obtain rfl := hC.fixed hs.two (by linarith [(h.high hs.base).1, hs.base.high])
  obtain ⟨g, a, a', g3, ha, ha', r, r', d, -⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := hC.sig.inj r r1 r2 (G.rank g).1 (G.rank g).2 one_pos ha.1
  rcases d with d | d
  · obtain rfl : a' = 1 := le_antisymm ha'.2 d
    exact .inr ⟨r, r', hC.tgt.1⟩
  · exact .inl (le_antisymm hC.tgt.2 (d.trans hC.tgt.1))

theorem tidy_sees (hyx : Y f ≤ X f) (h : Tidy G Z X Y p p f) (hS : G.Sees X p z Z) : Tidy G Z X Y p z f := by
  rcases h with h | ⟨r, -, h⟩
  · exact .inl h
  obtain ⟨-, g, s, s', hs, hs', rg, rg', -, d2, -⟩ := hS
  obtain ⟨rfl, rfl, -⟩ := r.inj rg (G.rank f).1 (G.rank f).2 (G.rank g).1 (G.rank g).2 one_pos hs.1
  rcases hs'.2.lt_or_eq with c | rfl
  · exact .inl (le_antisymm hyx ((d2 c).le.trans h))
  · exact .inr ⟨r, rg', h⟩

theorem tidy_go (h : Tidy G Z X Y p q f) (hM : Mix p q p' β) : Tidy G Z X Y p' q f := by
  refine h.imp id fun ⟨r, r', h⟩ => ⟨⟨?_, ?_⟩, r', h⟩
  · rw [hM.1, r.1, r'.1]; ring
  · rw [hM.2, r.2, r'.2]; ring

end abstract

section units

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l : Fin n} {col : Fin n → Fin m} {ρ Z Ξ q σ : ℝ}

/-- The leader is on its way from its place to its target, or it stays. -/
theorem evt_lead (hE : Evt col q x y x' y') (l : Fin n) : ∃ β, (0 ≤ β ∧ β ≤ 1) ∧ Mix (x l) (y l) (x' l) β := by
  have stay : x' l = x l → ∃ β : ℝ, (0 ≤ β ∧ β ≤ 1) ∧ Mix (x l) (y l) (x' l) β := fun h =>
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h]; ring, by rw [h]; ring⟩
  rcases hE with ⟨rfl, -⟩ | ⟨i, β, b0, b1, hi, hne, -⟩ | ⟨i, rfl, -⟩
  · exact stay rfl
  · by_cases hil : i = l
    · subst hil
      exact ⟨β, ⟨b0, b1⟩, by rw [hi, part_fst], by rw [hi, part_snd]⟩
    · exact stay (hne l (Ne.symm hil))
  · exact stay rfl

/-- **No target of a follower falls below `ρ - κ - 3/5`.** -/
theorem floor_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x) (hq : 0 ≤ q)
    (hI : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l)) (hf : ∀ f, ρ - (palette col).card - 3 / 5 ≤ hts l y f)
    (hE : Evt col q x y x' y') : ∀ f, ρ - (palette col).card - 3 / 5 ≤ hts l y' f := by
  rcases hE with ⟨-, rfl⟩ | ⟨i, β, -, -, -, -, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact hf
  · exact hf
  · intro f
    by_cases hfi : f.1 = i
    · subst hfi
      rcases foll_event ho hn hle hc hl hW hF hq f hQ hst hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩
      · show _ ≤ (y' f.1).2
        rw [hk, ← hy]; exact hf f
      · exact call_floor hC (call_low hI.1 hI.2 hC hS)
    · show _ ≤ (y' f.1).2
      rw [hne f.1 hfi]; exact hf f

/-- Places that fit give the leader a good view. -/
theorem fit_views (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (h : (geo ho hn col hle).Fit (hts l x) (x l) Ξ) :
    SevenSideEnds.Views col x l := by
  obtain ⟨hN, hI⟩ := order_fit ho hn hle hc h2 htw hl h
  have := Six.Service.inOrder_sound (SevenSideEnds.team_near (by omega) ho hc h2 htw hl hN) hI
  refine .inr ⟨col l, mem_palette col l, ?_⟩
  have e1 : (fun j => (x j, if j = l then col l else col j)) = fun j => (x j, col j) := funext fun j => by
    split_ifs with h
    · rw [h]
    · rfl
  rwa [e1]

theorem sees_fit {F : Type} {κ : ℕ} {G : Geo F κ} {X : F → ℝ} {p z : ℝ × ℝ} (h : G.Sees X p z Ξ) : G.Fit X p Ξ := by
  obtain ⟨hV, f, s, s', hs, -, hr, -, -, -, hr'⟩ := h
  exact ⟨hV, f, s, hs, hr, fun h => hr' (.inl h)⟩

/-- **A look of the leader in order**: it sees a service under `Z`, or it goes away. -/
theorem good_look (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x)
    (hs : Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l)) (hG : (geo ho hn col hle).Good Z (hts l x) (hts l y) (x l) (y l))
    (hy : y l = x l) (hne : ∀ j, j ≠ l → y' j = y j) {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hst : GridStep σ n (palette col) Q (x l).1 s) (hT : SevenOver.Toward q (x l) (y' l) s) :
    (geo ho hn col hle).Sees (hts l x) (x l) (y' l) Z ∨ Away ho hn col hle ρ Z x y' := by
  have h5 : 5 ≤ n := by omega
  have e1 : hts l y' = hts l y := funext fun f => by unfold hts; rw [hne f.1 f.2]
  have hB := hs.base
  have hG' := hG
  rw [hy] at hB hG
  have hT2 : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (x l) := ⟨hs.two, hs.one, .inl hG⟩
  obtain ⟨b1, b2⟩ := hG.high hB
  have b3 : (x l).2 ≤ ρ := by
    obtain ⟨g, a, a', -, ha, -, r, -⟩ := hG
    exact (r.box ((geo ho hn col hle).rank g).1 ((geo ho hn col hle).rank g).2 ha.1 ha.2).1.trans hB.high
  rcases lead_event ho hn hle hc h2 htw hl hW hF hQ hst hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hK, hno⟩
  · refine absurd ?_ (hT2.no_home hB hH)
    intro hp
    rw [hp] at b2; norm_num at b2
  · obtain rfl := hS.snd.fixed hs.two (by linarith [hB.high])
    exact .inl hS
  · obtain ⟨a, b, d⟩ := hT2.brk hB hK (hno Z)
    rw [← e1] at a b d
    exact .inr (away_of_near ho hn hle hc hl ⟨a, by rw [e1]; exact hs.floor, hs.two, hs.one⟩ d (by linarith) b3)

/-- **One event of the second phase in order**: it stays in order, or the leader goes away. -/
theorem good_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hc' : Cells x' e)
    (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x)
    (hq : 0 ≤ q) (hs : Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l))
    (hG : (geo ho hn col hle).Good Z (hts l x) (hts l y) (x l) (y l)) (hE : Evt col q x y x' y') :
    (Sec (geo ho hn col hle) ρ Z (hts l x') (hts l y') (x' l) (y' l) ∧ (geo ho hn col hle).Good Z (hts l x') (hts l y') (x' l) (y' l)) ∨
      Away ho hn col hle ρ Z x' y' := by
  have hI : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l) := ⟨hs.base, .inr ⟨hs.two, hs.one, .inl hG⟩⟩
  obtain ⟨Z', -, hI', h⟩ := evt_step ho hn hle hc h2 htw hl hW hF hq hI hE
  obtain ⟨rfl, ⟨a, b, d⟩, -⟩ := h ⟨hs.two, hs.one, .inl hG⟩
  have hs' : Sec (geo ho hn col hle) ρ Z' (hts l x') (hts l y') (x' l) (y' l) :=
    ⟨hI'.1, floor_next ho hn hle hc hl hW hF hq hI hs.floor hE, a, b⟩
  refine d.imp (fun d => ⟨hs', d⟩) fun d => ?_
  obtain ⟨β, ⟨b0, b1⟩, hM⟩ := evt_lead hE l
  obtain ⟨g, a, a', -, ha, ha', r, r', -⟩ := hG
  have rg := (geo ho hn col hle).rank g
  obtain ⟨c1, -, -, c2⟩ := r.box rg.1 rg.2 ha.1 ha.2
  obtain ⟨d1, -, -, d2⟩ := r'.box rg.1 rg.2 ha'.1 ha'.2
  rw [abs_le] at c2 d2
  refine away_of_near ho hn hle hc' (same_lead (by omega) hc hc' hl) hs' d ?_ ?_
  · refine lt_of_le_of_lt (b := (1 : ℝ) / 3) (abs_le.2 ⟨?_, ?_⟩) (by norm_num) <;> rw [hM.1]
    · exact mix_low b0 b1 c2.1 d2.1
    · exact mix_high b0 b1 c2.2 d2.2
  · rw [hM.2]; exact (mix_high b0 b1 c1 d1).trans hs.base.high

/-- A look of the follower `f` in order leaves no old target. -/
theorem tidy_look (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x) (hq : 0 ≤ q) (hs : Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l))
    (hG : (geo ho hn col hle).Good Z (hts l x) (hts l y) (x l) (y l)) (f : Team' l) (hne : y' l = y l)
    {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x f.1).2 x) col f.1 Q)
    (hst : GridStep σ n (palette col) Q (x f.1).1 s) (hT : SevenOver.Toward q (x f.1) (y' f.1) s) :
    Tidy (geo ho hn col hle) Z (hts l x) (hts l y') (x l) (y' l) f := by
  rw [hne]
  rcases foll_event ho hn hle hc hl hW hF hq f hQ hst hT with hk | ⟨Ξ, k, Ξ', hC, -⟩
  · exact .inl hk
  · exact tidy_call hs hG hC

/-- **One event leaves no old target**, if the leader does not go away. -/
theorem tidy_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x)
    (hq : 0 ≤ q) (hs : Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l))
    (hG : (geo ho hn col hle).Good Z (hts l x) (hts l y) (x l) (y l)) (hE : Evt col q x y x' y')
    (hA : ¬ Away ho hn col hle ρ Z x' y') {f : Team' l} (h : Tidy (geo ho hn col hle) Z (hts l x) (hts l y) (x l) (y l) f) :
    Tidy (geo ho hn col hle) Z (hts l x') (hts l y') (x' l) (y' l) f := by
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact h
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
      rw [e1]
      exact tidy_go (β := β) h ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩
    · rw [hne l (Ne.symm hil)]
      refine h.imp (fun h => ?_) id
      have h : (y' f.1).2 = (x f.1).2 := h
      show (y' f.1).2 = (x' f.1).2
      rw [SevenColumnFixed.move_rest h hi hne, h]
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
      have hS := (good_look ho hn hle hc h2 htw hl hW hF hs hG hy hne hQ hst hT).resolve_right hA
      rw [e1]
      rw [hy] at h
      exact tidy_sees (hs.base.yx f) h hS
    · have e2 := hne l (Ne.symm hil)
      by_cases hfi : f.1 = i
      · subst hfi
        exact tidy_look ho hn hle hc hl hW hF hq hs hG f e2 hQ hst hT
      · rw [e2]
        have e3 : hts l y' f = hts l y f := by unfold hts; rw [hne f.1 hfi]
        unfold Tidy
        rw [e3]; exact h

/-- **A good look of the leader when no old target is left**: a service in order, targets included. -/
theorem tidy_order (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hcy : Cells y e)
    (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l)
    (hyx : ∀ f, hts l y f ≤ hts l x f) (hxZ : ∀ f, hts l x f ≤ Z) (hy : y l = x l)
    (h : (geo ho hn col hle).Fit (hts l x) (x l) Z) (hT : ∀ f, Tidy (geo ho hn col hle) Z (hts l x) (hts l y) (x l) (y l) f) :
    Near (x l).1 0 ∧ InOrder col x y Z := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hN := (order_fit ho hn hle hc h2 htw hl h).1
  obtain ⟨hV, a, s, ⟨s0, s1⟩, hr, hclear⟩ := h
  have ra := (geo ho hn col hle).rank a
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  have hTm := SevenSideEnds.team_near h5 ho hc h2 htw hl hN
  have inn' : ∀ f, Foll n (x f).1 → f ≠ l := fun f hf e' => hf 0 hb (by rw [e']; exact hN)
  have one : ∀ {b l'}, Leads x b l' → b = 0 ∧ l' = l := fun {b l'} hl' => by
    obtain rfl := (base_odd ho).1 hl'.1
    exact ⟨rfl, lead_one h5 hc hl' hl⟩
  have hray : x l = onWay 0 Z (signalFor col x 0 Z a.1) s := (ray_iff ho hn col hle hc a (inn a) ra.1 ra.2).2 hr
  refine ⟨hN, .inl ⟨⟨?_, fun f hf => ?_, fun b l' hl' => ?_⟩, fun b l' hl' => ?_⟩, fun b l' hl' hno h0 => ?_⟩
  · obtain ⟨f, f', hf, hf', hcc⟩ := SevenCalledEnds.two_foll h2 htw l
    exact ⟨f, f', SevenSideEnds.foll_of (inn ⟨f, hf⟩), SevenSideEnds.foll_of (inn ⟨f', hf'⟩), hcc⟩
  · have hfl := inn' f hf
    have rf := (geo ho hn col hle).rank ⟨f, hfl⟩
    have y1 : (y f).1 = (x f).1 := SevenSideEnds.same_x h5 hc hcy (inn ⟨f, hfl⟩)
    have k1 : (y f).2 ≤ (x f).2 := hyx ⟨f, hfl⟩
    have k2 : (x f).2 ≤ Z := hxZ ⟨f, hfl⟩
    refine ⟨y1, ?_⟩
    have called : (geo ho hn col hle).Ray (x l) Z ⟨f, hfl⟩ ((geo ho hn col hle).r ⟨f, hfl⟩) 1 → rowOf col Z f ≤ (y f).2 →
        rowOf col Z f ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ Z ∧
          ∃ b l, Leads x b l ∧ Own b (x f).1 ∧ x l = signalFor col x b Z f ∧ y l = x l := fun h3 h4 =>
      ⟨h4, k1, k2, 0, l, hl, SevenSideEnds.own_zero _, (sig_iff ho hn col hle hc ⟨f, hfl⟩ (inn ⟨f, hfl⟩) rf.1 rf.2).2 h3, hy⟩
    rcases hT ⟨f, hfl⟩ with h | ⟨h3, -, h4⟩
    · have h : (y f).2 = (x f).2 := h
      rcases hV ⟨f, hfl⟩ with h1 | h1 | ⟨h1, -, h3⟩
      · exact .inl ⟨Prod.ext y1 h, .inl h1⟩
      · exact .inl ⟨Prod.ext y1 h, .inr h1⟩
      · exact .inr (called h3 (by rw [h]; exact h1.le))
    · exact .inr (called h3 h4)
  · obtain ⟨rfl, rfl⟩ := one hl'
    exact ⟨a.1, SevenSideEnds.foll_of (inn a), SevenSideEnds.own_zero _, s, s, s0, s1, s0, s1, hray, by rw [hy]; exact hray,
      fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    have key : OrdAt col x 0 Z (x l') := by
      rw [hray]
      refine ordAt_ray hTm hb (SevenSideEnds.foll_of (inn a)) (SevenSideEnds.own_zero _) s0 s1 fun h0 f hf _ hlt => ?_
      rw [sub_zero, sub_zero] at hlt
      have hfl := inn' f hf
      refine hclear h0 ⟨f, hfl⟩ ?_
      show |place e f| < |place e a.1|
      rw [inner_at h5 hc (inn a), inner_at h5 hc (inn ⟨f, hfl⟩)] at hlt; exact hlt
    exact ⟨key, by rw [hy]; exact key⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    have : s = 0 := by
      have b := (hr.box ra.1 ra.2 s0 s1).2.2.1
      rw [h0, mul_zero] at b
      exact (mul_eq_zero.1 b.symm).resolve_right ((geo ho hn col hle).pos a _ ra.1 ra.2).1.ne'
    rw [hr.2, this, zero_mul, sub_zero]
    exact Six.Service.row_card_le _ _

/-! ## The first phase -/

/-- **The state of a run after a dropped row**: the first phase, the second phase in order, or the leader goes away. -/
def Stage (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hle : ((e l : ℕ) : ℝ) = half n) (ρ Z : ℝ) (x y : Fin n → ℝ × ℝ) : Prop :=
  ((geo ho hn col hle).Base ρ Z (hts l x) (hts l y) (x l) (y l) ∧ (∀ f, ρ - (palette col).card - 3 / 5 ≤ hts l y f) ∧
    (geo ho hn col hle).One ρ Z (hts l x) (hts l y) (x l) (y l)) ∨
  (Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) ∧ (geo ho hn col hle).Good Z (hts l x) (hts l y) (x l) (y l)) ∨
  Away ho hn col hle ρ Z x y

theorem stage_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hc' : Cells x' e)
    (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x)
    (hq : 0 ≤ q) (h : Stage ho hn col hle ρ Z x y) (hE : Evt col q x y x' y') : ∃ Z', Stage ho hn col hle ρ Z' x' y' := by
  rcases h with ⟨hB, hf, h1⟩ | ⟨hs, hG⟩ | h
  · have hI : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l) := ⟨hB, .inl h1⟩
    have hf' := floor_next ho hn hle hc hl hW hF hq hI hf hE
    rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
    · exact ⟨Z, .inl ⟨hB, hf, h1⟩⟩
    · by_cases hil : i = l
      · subst hil
        have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
        obtain ⟨a, b, -⟩ := hI.go (β := β) (p' := x' i) ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩ b0 b1
        exact ⟨Z, .inl (by rw [e1]; exact ⟨a, hf', b h1⟩)⟩
      · have key : ∀ f : Team' l, hts l x' f ≤ hts l x f ∧ hts l y' f ≤ hts l x' f := fun f =>
          SevenColumnFixed.move_foll (hB.yx f) b0 b1 hi hne
        obtain ⟨a, b, -⟩ := hI.fall (fun f => (key f).1) fun f => (key f).2
        exact ⟨Z, .inl (by rw [hne l (Ne.symm hil)]; exact ⟨a, hf', b h1⟩)⟩
    · by_cases hil : i = l
      · subst hil
        have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
        rw [hy] at hB h1
        rcases lead_event ho hn hle hc h2 htw hl hW hF hQ hst hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hK, -⟩
        · obtain ⟨a, b⟩ := h1.home hB hH
          rw [← e1] at a b
          exact ⟨Z, .inl ⟨a, hf', b⟩⟩
        · obtain ⟨Z', -, a, b⟩ := h1.look hB hS
          have a' := a
          rw [← e1] at a b
          rcases b with b | ⟨b2, b1, b | b⟩
          · exact ⟨Z', .inl ⟨a, hf', b⟩⟩
          · exact ⟨Z', .inr (.inl ⟨⟨a, hf', b2, b1⟩, b⟩)⟩
          · rw [e1] at b
            exact absurd hS fun hS => b.still.no_look (a'.sink a'.low le_rfl a'.xZ a'.hp) b2 hS
        · obtain ⟨a, b⟩ := h1.brk hB hK
          rw [← e1] at a b
          exact ⟨Z, .inl ⟨a, hf', b⟩⟩
      · have e2 : y' l = y l := hne l (Ne.symm hil)
        have hj : ∀ j : Team' l, j ≠ ⟨i, hil⟩ → hts l y' j = hts l y j := fun j hj => by
          unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]
        rcases foll_event ho hn hle hc hl hW hF hq ⟨i, hil⟩ hQ hst hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩
        · have e1 : hts l y' = hts l y := funext fun j => by
            by_cases hji : j = ⟨i, hil⟩
            · rw [hji]; show (y' i).2 = (y i).2; rw [hk, hy]
            · exact hj j hji
          exact ⟨Z, .inl (by rw [e1, e2]; exact ⟨hB, hf, h1⟩)⟩
        · obtain ⟨Z', -, a, b⟩ := h1.call hB hj hC hS
          exact ⟨Z', .inl (by rw [e2]; exact ⟨a, hf', b⟩)⟩
  · exact ⟨Z, .inr (good_next ho hn hle hc hc' h2 htw hl hW hF hq hs hG hE)⟩
  · exact ⟨Z, .inr (.inr (away_next ho hn hle hc hc' hl hW (fun _ => hF) hq h hE))⟩

/-! ## The lane, `2/5` or more off the middle column -/

/-- **On the lane no view lets rule C act, at any height**: a sound view has the leader within `1/3` of the middle column, and a homecoming
with the leader at `2/5` is a complete break. -/
theorem lane_dark (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (h4 : 2 / 5 ≤ |(x l).1|)
    (i : Fin n) : ¬ Lit col x i := by
  have l0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at h4; norm_num at h4
  rintro (⟨H, h1, h2, -⟩ | ⟨S, hV, hS⟩)
  · obtain ⟨⟨-, c4⟩, c5⟩ := h2 0 l hl
    rw [offs_mid] at c4 c5
    have h5 : |(x l).1| = 2 / 5 := le_antisymm c4 h4
    refine hW ⟨(x l).2, fun b' l' hl' => ?_, fun f hf => ?_⟩
    · obtain rfl := (base_odd ho).1 hl'.1
      rw [lead_one hn hc hl' hl, offs_mid]; exact ⟨h5, rfl⟩
    · rw [h1 f hf, c5, h5]; linarith
  · obtain ⟨-, Ξ, h, -⟩ := sound_facts ho hn hc hl l0 hV hS
    have := sq_abs (x l).1
    nlinarith [sq_nonneg ((x l).2 - Ξ)]

/-- A pending move of a break that starts on the lane ends on the lane. -/
theorem lane_mode {κ : ℕ} {R : ℝ} {a z : ℝ × ℝ} (h : Mode κ x R a z) (h4 : 2 / 5 ≤ |a.1|) : 2 / 5 ≤ |z.1| := by
  rcases h with ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, ⟨h, -⟩ | ⟨h, -⟩⟩
  · rw [h]; exact h4
  · exact h4.trans h
  · exact h4.trans h
  · exact h

theorem mode_side {κ : ℕ} {R : ℝ} {a z : ℝ × ℝ} (h : Mode κ x R a z) : 0 ≤ a.1 * z.1 := by
  rcases h with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩
  · rw [h]; exact mul_self_nonneg _
  · exact h
  · exact h

end units

section runs

open SevenOver (Looking unit_event robot_event completes_aims epochs_falls part_le_max)
open SevenRow (break_dest)
open SevenRowRest (cells_run Dropped)
open SevenColumnFixed (run_next gate_or_stay view_gate)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Z : ℝ} {s t a b T N : ℕ}

theorem dark_stays {n m : ℕ} {x : Fin n → ℝ × ℝ} {i : Fin n} {col : Fin n → Fin m} (h : ¬ Lit col x i) (hW : ¬ ∃ h, WaitX x h) {σ : ℝ}
    {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hi : Inner n (x i).1) : s = ((x i).1, 0) :=
  (gate_or_stay (fun hH => h (.inl hH)) hW hQ hs hi).resolve_right fun hG => h (.inr (view_gate hQ hG))

/-- **A break in which no view lets a robot act on rule C ends within `2 N + 1` epochs**, for odd `n`; no follower has to stay high.  The count is
that of `SevenColumnFixed.out_ends`, with its state `Out` replaced by what the count uses. -/
theorem still_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {l : Fin w.1.n} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (key : ∀ t, s ≤ t → t ≤ T → SevenColumnFixed.Down (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ l ∧
      (¬ ∃ h, WaitX (placesAt r α c t) h) ∧ ¬ SevenSideEnds.Views w.1.col (placesAt r α c t) l ∧ ∀ i, ¬ Lit w.1.col (placesAt r α c t) i)
    (room : ∀ t, s ≤ t → t ≤ T → (placesAt r α c t l).2 - |(placesAt r α c t l).1| ≤ ρ - 1 / 10 ∧
      (aimsAt r α c t l).2 - |(aimsAt r α c t l).1| ≤ ρ - 1 / 10)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N + N) s T) : False := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  have hsT := epochs_le hT
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  obtain ⟨B, hA, hB⟩ := epochs_add (1 + N) hT
  obtain ⟨A, h1A, hAB⟩ := epochs_add 1 hA
  have sA := epochs_le h1A
  have AB := epochs_le hAB
  have BT := epochs_le hB
  -- the leader
  have hl := (key s le_rfl (by omega)).1.lead
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  have wide : ∀ t ≥ s, |(placesAt r α c t l).1| ≤ 1 / 2 ∧ |(aimsAt r α c t l).1| ≤ 1 / 2 := fun t ht => by
    obtain ⟨-, e', he⟩ := fr t ht
    have a := (hl₀ t ht).2
    have a' := (same_lead (x' := aimsAt r α c t) hn (fun j => (he j).1) (fun j => (he j).2) (hl₀ t ht)).2
    unfold Wide at a a'
    rw [ite_eq_left rfl] at a a'
    exact ⟨a, a'⟩
  -- after one epoch the followers rest
  have rest : ∀ t, s ≤ t → t < T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (Looking r α c t f ∨ (aimsAt r α c t f).2 = (placesAt r α c t f).2) →
      (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 → (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
    intro t ht htT f hf hh
    obtain ⟨-, a', -, dk⟩ := key t ht htT.le
    have look : Looking r α c t f → (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 →
          (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
      rintro ⟨h1, -, -, Q, σ, z, hQ, hs, hTo⟩
      rw [dark_stays (dk f) a' hQ hs hf] at hTo
      obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (placesAt r α c t f).2) hq.le (by rwa [sub_self]) le_rfl
      rw [h1]
      exact ⟨le_antisymm c3 c2, fun _ => rfl⟩
    rcases robot_event hδ hr hn h2 (fr t ht) f with ⟨β, b0, b1, h1, h3⟩ | hk
    · rcases hh with hk | hh
      · exact look hk
      · have : (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 := by rw [h1, part_snd, hh]; ring
        exact ⟨by rw [h3, hh, this], fun _ => this⟩
    · exact look hk
  have inn : ∀ t t', s ≤ t → s ≤ t' → ∀ f, Inner w.1.n (placesAt r α c t f).1 → Inner w.1.n (placesAt r α c t' f).1 :=
    fun t t' h1 h3 f hf => same_inner hn (hc t h1) (hc t' h3) hf
  have still : ∀ t, A ≤ t → t ≤ T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (aimsAt r α c t f).2 = (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 = (placesAt r α c A f).2 := by
    have base : ∀ f, Inner w.1.n (placesAt r α c A f).1 → (aimsAt r α c A f).2 = (placesAt r α c A f).2 := by
      intro f hf
      obtain ⟨u, hu, huA⟩ := h1A
      have huA : u ≤ A := huA
      obtain ⟨a, b, a1, a2, a3, a4, -⟩ := hu.2 f
      have : ∀ t, a + 1 ≤ t → t ≤ A → (aimsAt r α c t f).2 = (placesAt r α c t f).2 := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          intro _
          exact (rest a a1 (by omega) f (inn A a sA a1 f hf)
            (.inl ((unit_event hδ hr hn h2 (fr a a1)).2.2 f a4))).1
        | succ t ht ih =>
          intro h3
          exact (rest t (by omega) (by omega) f (inn A t sA (by omega) f hf) (.inr (ih (by omega)))).1
      exact this A (by omega) le_rfl
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ f hf => ⟨base f hf, rfl⟩
    | succ t ht ih =>
      intro h3 f hf
      have hf := inn (t + 1) t (by omega) (by omega) f hf
      obtain ⟨a, a'⟩ := ih (by omega) f hf
      obtain ⟨b, b'⟩ := rest t (by omega) (by omega) f hf (.inr a)
      exact ⟨b, (b' a).trans a'⟩
  -- the least height of a follower
  obtain ⟨g, hg, hmin⟩ : ∃ g, Inner w.1.n (placesAt r α c A g).1 ∧ ∀ f, Inner w.1.n (placesAt r α c A f).1 →
      (placesAt r α c A g).2 ≤ (placesAt r α c A f).2 := by
    obtain ⟨f₀, hf₀⟩ := inner_ex hn (hc A sA)
    obtain ⟨g, hg, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Inner w.1.n (placesAt r α c A f).1)
      (fun f => (placesAt r α c A f).2) ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₀⟩⟩
    exact ⟨g, (Finset.mem_filter.1 hg).2, fun f hf => hm f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)⟩
  set W := (placesAt r α c A g).2 with hWd
  have hWρ : ρ - κ - 3 / 5 ≤ W := by
    have a := (key A sA (by omega)).1.foll g hg
    exact a.1.trans a.2.1
  -- a Look of the leader
  have look : ∀ t, A ≤ t → t < T → Looking r α c t l →
      (|(placesAt r α c t l).1| ≤ 2 / 5 ∧ W + 1 / 10 < (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(placesAt r α c t l).1| ≤ |(aimsAt r α c (t + 1) l).1| ∧
        1 / 2 - |(aimsAt r α c (t + 1) l).1| ≤ max 0 (1 / 2 - |(placesAt r α c t l).1| - δ / α)) ∨
      ((placesAt r α c t l).2 ≤ W - 2 * κ - 2 ∧ (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α)) ∨
      (W - 2 * κ - 2 < (placesAt r α c t l).2 ∧ (aimsAt r α c (t + 1) l).1 = (placesAt r α c t l).1 ∧
        (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) ≤ max 0 ((placesAt r α c t l).2 - (W - 2 * κ - 2) - δ / α)) := by
    rintro t ht htT ⟨-, -, -, Q, σ, z, hQ, hs, hTo⟩
    have hst := sA.trans ht
    obtain ⟨a, a', nv, -⟩ := key t hst htT.le
    obtain ⟨V, ⟨f, hf, e1⟩, hV, hd⟩ := break_dest ho hn (hc t hst) a.off a' hQ
        (leader_breaks ho a' hQ hs (hl₀ t hst) (fun h => nv (.inl h))
          fun h => nv (.inr h)) (hl₀ t hst)
    have eV : V = W := by
      refine le_antisymm ?_ ?_
      · have h1 := inn A t sA hst g hg
        exact (hV g h1).trans (still t ht htT.le g h1).2.le
      · rw [← e1, (still t ht htT.le f hf).2]
        exact hmin f (inn t A hst sA f hf)
    subst eV
    rcases hd with ⟨d, d1, S, t1, t3, rfl⟩ | ⟨d, S, t1, t3, rfl⟩ | ⟨d, d1, rfl⟩
    · obtain ⟨g1, -, g3, -⟩ := toward_side hq.le hTo t1 t3
      obtain ⟨g3, -, g5⟩ := g3 (by linarith)
      exact .inl ⟨d, d1, g1, g3, g5⟩
    · obtain ⟨g1, -, g3, g4⟩ := toward_side hq.le hTo t1 t3
      refine .inr (.inl ⟨by linarith, g1, ?_⟩)
      rcases le_total |(placesAt r α c t l).1| (2 / 5) with k | k
      · obtain ⟨k1, k2, k3⟩ := g3 k
        rw [abs_of_nonpos (show |(aimsAt r α c (t + 1) l).1| - 2 / 5 ≤ 0 by linarith),
          abs_of_nonpos (show |(placesAt r α c t l).1| - 2 / 5 ≤ 0 by linarith), neg_sub, neg_sub]
        exact ⟨by linarith, k3⟩
      · obtain ⟨k1, k2, k3⟩ := g4 k
        rw [abs_of_nonneg (show 0 ≤ |(aimsAt r α c (t + 1) l).1| - 2 / 5 by linarith),
          abs_of_nonneg (show 0 ≤ |(placesAt r α c t l).1| - 2 / 5 by linarith)]
        exact ⟨by linarith, k3⟩
    · obtain ⟨g1, -, g3, g4⟩ := hTo.vert hq.le (by linarith)
      exact .inr (.inr ⟨by linarith, g1, g3, g4⟩)
  have aim_at : ∀ t, Looking r α c t l → aimsAt r α c t l = placesAt r α c t l := fun t hk => hk.2.1
  -- places and targets of the leader: no move up, one side
  have mode : ∀ t, s ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ (placesAt r α c t l).2 ∧
      0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 := by
    intro t ht htT
    have hM := (key t ht htT).1.mode
    rcases hM with ⟨a, -, a1⟩ | ⟨a, a1, -⟩ | ⟨a, -, a1, -⟩
    · exact ⟨a1, by rw [a]; exact mul_self_nonneg _⟩
    · exact ⟨a.le, a1⟩
    · exact ⟨a.le, a1⟩
  -- the leader comes down
  obtain ⟨u, Au, uB, hu⟩ : ∃ u, A ≤ u ∧ u ≤ B ∧ (aimsAt r α c u l).2 ≤ W - 2 * κ - 2 := by
    by_contra hcon
    push Not at hcon
    have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
    have f := epochs_falls (i := l) (d := min (δ / α) (1 / 10)) hd0
      (X := fun t => (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|))
      (Y := fun t => (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)) N hAB
      (fun t h1 h3 => by
        rcases robot_event hδ hr hn h2 (fr t (sA.trans h1)) l with ⟨β, b0, b1, k1, k3⟩ | hk
        · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
          have m := (mode t (sA.trans h1) (by omega)).2
          show (placesAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c (t + 1) l).1|) ≤ _
          rw [k1, part_fst, part_snd, abs_mix m b0 b1]
          refine le_trans (le_of_eq ?_) (part_le_max b0 b1)
          ring
        · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
          show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
            (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)
          have c1 := hcon t h1 h3.le
          rw [aim_at t hk] at c1 ⊢
          rcases look t h1 (by omega) hk with ⟨-, -, a1, a3, -⟩ | ⟨a1, -⟩ | ⟨-, a1, a3, -⟩
          · linarith
          · linarith
          · rw [a1]; linarith)
      (fun t h1 h3 => ⟨fun hk => by
        have hk := (unit_event hδ hr hn h2 (fr t (sA.trans h1))).2.2 l hk
        have c1 := hcon t h1 h3.le
        have c3 := hcon (t + 1) (by omega) (by omega)
        rw [aim_at t hk] at c1
        have m1 := min_le_left (δ / α) (1 / 10)
        have m3 := min_le_right (δ / α) (1 / 10)
        refine le_max_of_le_right ?_
        show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
          (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|) - _
        rcases look t h1 (by omega) hk with ⟨a, -, a1, -, a3⟩ | ⟨a1, -⟩ | ⟨-, a1, -, a3⟩
        · rcases le_max_iff.1 a3 with a3 | a3 <;> linarith
        · linarith
        · rw [a1]
          rcases le_max_iff.1 a3 with a3 | a3 <;> linarith,
        fun hk => by simp only [completes_aims hk]⟩)
    have b1 : max ((placesAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c A l).1|))
        ((aimsAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c A l).1|)) - N * min (δ / α) (1 / 10) ≤ 0 := by
      obtain ⟨a, a4⟩ := room A sA (by omega)
      rw [sub_nonpos]
      refine (max_le ?_ ?_).trans hN
      · linarith
      · linarith
    rw [max_eq_left b1] at f
    have f := (le_max_right _ _).trans f
    have := hcon B AB le_rfl
    linarith [(wide B (sA.trans AB)).2]
  have low : ∀ t, u ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ W - 2 * κ - 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hu
    | succ t ht ih =>
      intro h3
      have i1 := ih (by omega)
      rcases robot_event hδ hr hn h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · rw [k3]; exact i1
      · rw [aim_at t hk] at i1
        rcases look t (by omega) (by omega) hk with ⟨-, -, a1, -⟩ | ⟨-, a1, -⟩ | ⟨-, -, a1, -⟩ <;> linarith
  -- then it goes to `2/5`
  have side : ∀ t, B ≤ t → t < T → Looking r α c t l →
      |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α) := by
    intro t h1 h3 hk
    have i1 := low t (by omega) h3.le
    rw [aim_at t hk] at i1
    rcases look t (by omega) h3 hk with ⟨-, a1, -⟩ | ⟨-, -, a1⟩ | ⟨a1, -⟩
    · linarith
    · exact a1
    · linarith
  have f := epochs_falls (i := l) (d := δ / α) hq.le (X := fun t => |(|(placesAt r α c t l).1| - 2 / 5)|)
    (Y := fun t => |(|(aimsAt r α c t l).1| - 2 / 5)|) N hB
    (fun t h1 h3 => by
      rcases robot_event hδ hr hn h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
        have m := (mode t (by omega) h3.le).2
        show |(|(placesAt r α c (t + 1) l).1| - 2 / 5)| ≤ max |(|(placesAt r α c t l).1| - 2 / 5)| |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [k1, part_fst, abs_mix m b0 b1]
        refine le_trans ?_ (part_le_max b0 b1)
        have e1 : |(placesAt r α c t l).1| + β * (|(aimsAt r α c t l).1| - |(placesAt r α c t l).1|) - 2 / 5 =
            (1 - β) * (|(placesAt r α c t l).1| - 2 / 5) + β * (|(aimsAt r α c t l).1| - 2 / 5) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)]
        ring
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        show |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [aim_at t hk]
        exact (side t h1 h3 hk).1)
    (fun t h1 h3 => ⟨fun hk => (side t h1 h3 ((unit_event hδ hr hn h2 (fr t (by omega))).2.2 l hk)).2,
      fun hk => by simp only [completes_aims hk]⟩)
  have b1 : max |(|(placesAt r α c B l).1| - 2 / 5)| |(|(aimsAt r α c B l).1| - 2 / 5)| - N * (δ / α) ≤ 0 := by
    obtain ⟨a, a'⟩ := wide B (by omega)
    have m1 := mul_le_mul_of_nonneg_left (min_le_left (δ / α) (1 / 10)) (Nat.cast_nonneg (α := ℝ) N)
    rw [sub_nonpos]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [abs_nonneg (placesAt r α c B l).1, abs_nonneg (aimsAt r α c B l).1]
  rw [max_eq_left b1] at f
  have f := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans f) (abs_nonneg _))
  have sT : s ≤ T := by omega
  obtain ⟨a, a', -⟩ := key T sT le_rfl
  have hWT : ∀ f, Inner w.1.n (placesAt r α c T f).1 → W ≤ (placesAt r α c T f).2 := fun f hf => by
    rw [(still T (by omega) le_rfl f hf).2]; exact hmin f (inn T A sT sA f hf)
  have hlow := low T (by omega) le_rfl
  have hh : (placesAt r α c T l).2 ≤ W - 2 * κ - 2 := by
    have hM := a.mode
    rcases hM with ⟨-, d, -⟩ | ⟨d, -, -, f, hf, d1⟩ | ⟨d, -⟩
    · exact absurd (by linarith) d
    · linarith [hWT f hf]
    · linarith
  refine a' ⟨(placesAt r α c T l).2, fun b l' hl' => ?_, fun f hf => by linarith [hWT f hf]⟩
  obtain rfl := (base_odd ho).1 hl'.1
  rw [lead_one hn (hc T sT) hl' (hl₀ T sT), SevenRow.offs_mid]
  exact ⟨by linarith, rfl⟩

/-- A look of the leader, with the sign of the coordinate system. -/
theorem look_sign (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {i : Fin w.1.n} (h : r.Looks t i) : SevenCalledEnds.Eye r α c t i :=
  SevenCalledEnds.eye_of hδ hn h2 hFr ((run_event hr fun _ _ e => hFr.inj hn (congrArg (fun q : P => q 0) e)).2 i h)

/-- **The way of the leader after a look without a good view ends**, for odd `n ≥ 7`, within `3 N + 1` epochs: in a settled break; or a view of
the final phase occurs while the leader is still on the middle column.  No follower has to be left at the height `Z`. -/
theorem away_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} (hle : ((e l : ℕ) : ℝ) = half w.1.n) (hFr : Framed α c (r.posAt b) (aimAt r b))
    (hR : ∀ t ≥ b, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l ∧ Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t)
      (placesAt r α c (t + 1)) (aimsAt r α c (t + 1))) (h : Away ho hn w.1.col hle ρ Z (placesAt r α c b) (aimsAt r α c b))
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (N + (1 + N + N)) b T) :
    ∃ u, b ≤ u ∧ u ≤ T ∧ ((Settled (placesAt r α c u) (aimsAt r α c u) ∧
        SevenColumnFixed.Down (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ l) ∨
      FinX w.1.col (placesAt r α c u) ∧ (placesAt r α c u l).1 = 0) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  have fr : ∀ t ≥ b, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c b hFr
  by_contra hno
  push Not at hno
  have wait : ∀ t ≥ b, t ≤ T → Away ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) → ¬ ∃ h, WaitX (placesAt r α c t) h := by
    rintro t ht htT ⟨-, -, -, hD⟩ hW
    have h0 : (placesAt r α c t l).1 ≠ 0 := fun h0 => by
      obtain ⟨h, h1, -⟩ := hW
      have := (h1 0 l (hR t ht).2.1).1
      rw [offs_mid, h0, abs_zero] at this; norm_num at this
    exact (hno t ht htT).1 ((hD h0).settled ho h5 (hR t ht).1 hW) (hD h0)
  have fin : ∀ t ≥ b, t ≤ T → (placesAt r α c t l).1 = 0 → ¬ FinX w.1.col (placesAt r α c t) := fun t ht htT h0 h => (hno t ht htT).2 h h0
  have key : ∀ t ≥ b, t ≤ T → Away ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih =>
      intro hT
      have a := ih (by omega)
      obtain ⟨hc, hl, hE⟩ := hR t ht
      exact away_next ho hn hle hc (hR (t + 1) (by omega)).1 hl (wait t ht (by omega) a) (fin t ht (by omega)) hq a hE
  obtain ⟨C, hC, hCT⟩ := epochs_add N hT
  have bC := epochs_le hC
  have CT := epochs_le hCT
  -- outwards to the lane
  have d0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq (by norm_num)
  have f := epochs_falls (i := l) d0 (X := fun t => max 0 (2 / 5 - |(placesAt r α c t l).1|))
    (Y := fun t => max 0 (2 / 5 - |(aimsAt r α c t l).1|)) N hC
    (fun t h1 h3 => by
      have A := key t h1 (by omega)
      obtain ⟨hc, hl, -⟩ := hR t h1
      rcases robot_event hδ hr h5 h2 (fr t h1) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
        show max 0 (2 / 5 - |(placesAt r α c (t + 1) l).1|) ≤ _
        rw [k1, part_fst, abs_mix (lost_side A.2.1) b0 b1]
        refine max_le (le_max_of_le_left (le_max_left _ _)) ?_
        have := part_le_max (a := 2 / 5 - |(placesAt r α c t l).1|) (b := 2 / 5 - |(aimsAt r α c t l).1|) b0 b1
        refine le_trans (le_of_eq (by ring)) (this.trans (max_le_max (le_max_right _ _) (le_max_right _ _)))
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        obtain ⟨-, hy, -, Q, σ, z, hQ, hs, hTo⟩ := hk
        have hW := wait t h1 (by omega) A
        have nv := away_views ho hn hle hc hl hW (fin t h1 (by omega)) A
        have hK := lead_breaks ho h5 hc hW hQ (leader_breaks ho hW hQ hs hl (fun h => nv (.inl h)) fun h => nv (.inr h)) hl hTo
        show max 0 (2 / 5 - |(aimsAt r α c (t + 1) l).1|) ≤ max 0 (2 / 5 - |(aimsAt r α c t l).1|)
        rw [hy]
        rcases hK with ⟨-, -, hK⟩ | ⟨hK, -⟩
        · refine max_le (le_max_left _ _) ?_
          rcases (abs_nonneg (placesAt r α c t l).1).lt_or_eq with p0 | p0
          · rcases le_total |(placesAt r α c t l).1| (2 / 5) with c | c
            · exact le_max_of_le_right (by linarith [hK _ p0 c le_rfl])
            · exact le_max_of_le_left (by linarith [hK (2 / 5) (by norm_num) le_rfl c])
          · exact le_max_of_le_right (by rw [← p0]; linarith [abs_nonneg (aimsAt r α c (t + 1) l).1])
        · rw [hK])
    (fun t h1 h3 => ⟨fun hk => by
        have A := key t h1 (by omega)
        obtain ⟨hc, hl, -⟩ := hR t h1
        obtain ⟨-, -, -, Q, σ, z, hσ, hQ, hs, hTo⟩ := look_sign hδ hr h5 h2 (fr t h1) hk
        have := away_look ho hn hle hc hl (wait t h1 (by omega) A) (fin t h1 (by omega)) hq A hσ hQ hs hTo
        refine max_le (le_max_left _ _) (this.trans (max_le (le_max_left _ _) (le_max_of_le_right ?_)))
        exact sub_le_sub (le_max_right _ _) (min_le_left _ _),
      fun hk => by simp only [completes_aims hk]⟩)
  have b1 : max (max 0 (2 / 5 - |(placesAt r α c b l).1|)) (max 0 (2 / 5 - |(aimsAt r α c b l).1|)) - N * min (δ / α) (1 / 10) ≤ 0 := by
    have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    rw [sub_nonpos]
    refine (max_le (max_le ?_ ?_) (max_le ?_ ?_)).trans hN <;>
      linarith [abs_nonneg (placesAt r α c b l).1, abs_nonneg (aimsAt r α c b l).1]
  rw [max_eq_left b1] at f
  have f1 := (le_max_right _ _).trans ((le_max_left _ _).trans f)
  have f2 := (le_max_right _ _).trans ((le_max_right _ _).trans f)
  have down : ∀ t ≥ b, t ≤ T → 2 / 5 ≤ |(placesAt r α c t l).1| →
      SevenColumnFixed.Down (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ l := fun t ht htT h4 =>
    (key t ht htT).2.2.2 fun h0 => by rw [h0, abs_zero] at h4; norm_num at h4
  -- it stays on the lane
  have lane : ∀ t ≥ C, t ≤ T → 2 / 5 ≤ |(placesAt r α c t l).1| ∧ 2 / 5 ≤ |(aimsAt r α c t l).1| := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨by linarith, by linarith⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨a, a'⟩ := ih (by omega)
      rcases robot_event hδ hr h5 h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨?_, by rw [k3]; exact a'⟩
        rw [k1, part_fst, abs_mix (lost_side (key t (by omega) (by omega)).2.1) b0 b1]
        exact mix_low b0 b1 a a'
      · have e1 : 2 / 5 ≤ |(placesAt r α c (t + 1) l).1| := by rw [hk.1]; exact a
        exact ⟨e1, lane_mode (down (t + 1) (by omega) hT e1).mode e1⟩
  refine still_ends (ρ := ρ) (l := l) hδ hr ho h5 h2 (fr C bC) (fun t ht htT => ?_) (fun t ht htT => ?_) hN hCT
  · obtain ⟨hc, hl, -⟩ := hR t (by omega)
    have A := key t (by omega) htT
    have hW := wait t (by omega) htT A
    exact ⟨down t (by omega) htT (lane t ht htT).1, hW, away_views ho hn hle hc hl hW (fin t (by omega) htT) A,
      lane_dark ho h5 hc hl hW (lane t ht htT).1⟩
  · obtain ⟨l1, l2⟩ := lane t ht htT
    have D := down t (by omega) htT l1
    have := SevenRow.mode_le D.mode
    constructor <;> linarith [D.low]

/-- **The data of a run after a dropped row**, with the state of the leader in the second phase. -/
theorem run_stage (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n),
      (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l ∧ Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t)
        (placesAt r α c (t + 1)) (aimsAt r α c (t + 1))) ∧
      ∀ t ≥ s, Open r α c s t → ∃ Z, Stage ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨e, l, hle, h1, h3⟩ := run_held hδ hr ho hn h2 hFr hD
  refine ⟨e, l, hle, h1, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    intro hO
    obtain ⟨Z, hI⟩ := h3 s le_rfl hO
    obtain ⟨hc, hl, -⟩ := h1 s le_rfl
    have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have hf : ∀ f : Team' l, ρ - 1 / 10 ≤ hts l (aimsAt r α c s) f := fun f => (hD.1.2 f.1 ((inner_ne ho h5 hc hl).2 f.2)).1
    refine ⟨Z, .inl ⟨hI.1, fun f => by linarith [hf f], hI.2.resolve_right fun h => ?_⟩⟩
    obtain ⟨g, -, hg⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) 2 (.inr (.inl rfl))
    linarith [hf g, hI.1.yx g, h.1 g hg, (geo ho hn w.1.col hle).ro_le (Z := Z) g, hI.1.high]
  | succ t ht ih =>
    intro hO
    obtain ⟨Z, hZ⟩ := ih (hO.sub (Nat.le_succ t))
    obtain ⟨hW, hF⟩ := hO t ht (Nat.lt_succ_self t)
    obtain ⟨hc, hl, hE⟩ := h1 t ht
    exact stage_next ho hn hle hc (h1 (t + 1) (by omega)).1 h2 w.2.2.2 hl hW hF (div_pos hδ hFr.1).le hZ hE

/-- After a call of a follower at distance 3 or more the leader is in order, or it goes away. -/
theorem far_stage (hδ : 0 < δ) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (hα : 0 < α) {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n}
    (hle : ((e l : ℕ) : ℝ) = half w.1.n) (hc : Cells (placesAt r α c a) e) (hl : Leads (placesAt r α c a) 0 l)
    (hE : Evt w.1.col (δ / α) (placesAt r α c a) (aimsAt r α c a) (placesAt r α c (a + 1)) (aimsAt r α c (a + 1)))
    (hW : ¬ ∃ h, WaitX (placesAt r α c a) h) (hF : ¬ FinX w.1.col (placesAt r α c a))
    (h : Stage ho hn w.1.col hle ρ Z (placesAt r α c a) (aimsAt r α c a)) (hC : FarCall r α c ρ a) :
    (Sec (geo ho hn w.1.col hle) ρ Z (hts l (placesAt r α c a)) (hts l (aimsAt r α c a)) (placesAt r α c a l) (aimsAt r α c a l) ∧
      (geo ho hn w.1.col hle).Good Z (hts l (placesAt r α c a)) (hts l (aimsAt r α c a)) (placesAt r α c a l) (aimsAt r α c a l)) ∨
    Away ho hn w.1.col hle ρ Z (placesAt r α c a) (aimsAt r α c a) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hα).le
  refine h.resolve_left fun ⟨hB, _, h1⟩ => ?_
  obtain ⟨g, hg, hg2, hg3⟩ := hC
  have hne := (inner_ne ho h5 hc hl).1 hg
  have hu : 3 ≤ |(geo ho hn w.1.col hle).u ⟨g, hne⟩| := by
    rw [col_dist ho hn w.1.col hle hc hg hne] at hg2
    rcases (geo ho hn w.1.col hle).cols ⟨g, hne⟩ with h | h | h <;> linarith
  rcases hg3 with hg3 | hg3
  · exact absurd (h1.1 ⟨g, hne⟩ hu) (not_le.2 hg3)
  · rcases hE with ⟨-, h4⟩ | ⟨-, -, -, -, -, -, h4⟩ | ⟨i, -, hy, h4, Q, σ, s', hQ, hs, hT⟩
    · exact hg3 (by rw [h4])
    · exact hg3 (by rw [h4])
    · by_cases hgi : g = i
      · subst hgi
        rcases foll_event ho hn hle hc hl hW hF hq ⟨g, hne⟩ hQ hs hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩
        · exact hg3 (by rw [hy]; exact hk)
        · exact h1.not_far hB hC hS hu
      · exact hg3 (by rw [h4 g hgi])

/-- A settled break on the way of the leader is near the row. -/
theorem done_of_settled (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} (hc : Cells (placesAt r α c t) e)
    (h : Settled (placesAt r α c t) (aimsAt r α c t))
    (hD : SevenColumnFixed.Down (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ l) : SevenSideEnds.Done r α c ρ t :=
  ⟨.inr (.inl h), hD.close ho hn hc⟩

/-- **The second phase ends**, for odd `n ≥ 7`, within `3 N + 3` epochs: the start is over near the row, or a view of the final phase occurs. -/
theorem second_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} (hle : ((e l : ℕ) : ℝ) = half w.1.n) (hFr : Framed α c (r.posAt a) (aimAt r a))
    (hR : ∀ t ≥ a, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l ∧ Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t)
      (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)))
    (h : (Sec (geo ho hn w.1.col hle) ρ Z (hts l (placesAt r α c a)) (hts l (aimsAt r α c a)) (placesAt r α c a l) (aimsAt r α c a l) ∧
        (geo ho hn w.1.col hle).Good Z (hts l (placesAt r α c a)) (hts l (aimsAt r α c a)) (placesAt r α c a l) (aimsAt r α c a l)) ∨
      Away ho hn w.1.col hle ρ Z (placesAt r α c a) (aimsAt r α c a))
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (2 + (N + (1 + N + N))) a T) :
    ∃ u, a ≤ u ∧ u ≤ T ∧ (SevenSideEnds.Done r α c ρ u ∨ FinX w.1.col (placesAt r α c u)) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  have fr : ∀ t ≥ a, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c a hFr
  by_contra hno
  push Not at hno
  obtain ⟨C, hC, hCT⟩ := epochs_add 2 hT
  have CT := epochs_le hCT
  -- the leader never goes away before `C`
  have stay : ∀ t ≥ a, t ≤ C → ¬ Away ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := fun t ht htC h => by
    obtain ⟨u, tu, uT, hu⟩ := away_ends hδ hr ho hn h2 hle (fr t ht) (fun u hu => hR u (by omega)) h hN (epochs_earlier htC hCT)
    rcases hu with ⟨h1, h3⟩ | ⟨h1, -⟩
    · exact (hno u (by omega) uT).1 (done_of_settled ho h5 (hR u (by omega)).1 h1 h3)
    · exact (hno u (by omega) uT).2 h1
  have good : ∀ t ≥ a, t ≤ C → Sec (geo ho hn w.1.col hle) ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l)
        (aimsAt r α c t l) ∧
      (geo ho hn w.1.col hle).Good Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) ∧
      ¬ ∃ h, WaitX (placesAt r α c t) h := by
    have wait : ∀ {t}, t ≥ a → (geo ho hn w.1.col hle).Base ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l)
        (aimsAt r α c t l) → (geo ho hn w.1.col hle).Good Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l)
        (aimsAt r α c t l) → ¬ ∃ h, WaitX (placesAt r α c t) h := by
      rintro t ht hB hG ⟨h, h1, -⟩
      have a1 := (h1 0 l (hR t ht).2.1).1
      rw [offs_mid] at a1
      have a3 := (hG.high hB).2
      rw [a1] at a3; norm_num at a3
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro hh
      obtain ⟨h1, h3⟩ := h.resolve_right (stay a le_rfl hh)
      exact ⟨h1, h3, wait le_rfl h1.base h3⟩
    | succ t ht ih =>
      intro hh
      obtain ⟨h1, h3, h4⟩ := ih (by omega)
      obtain ⟨hc, hl, hE⟩ := hR t ht
      obtain ⟨g1, g2⟩ := (good_next ho hn hle hc (hR (t + 1) (by omega)).1 h2 w.2.2.2 hl h4 (hno t ht (by omega)).2 hq h1 h3 hE).resolve_right
        (stay (t + 1) (by omega) hh)
      exact ⟨g1, g2, wait (by omega) g1.base g2⟩
  obtain ⟨B, hB, ⟨C', hB', hC'⟩⟩ := hC
  have hC' : C' ≤ C := hC'
  have aB := hB.1
  have BC := hB'.1
  -- in the first epoch every follower looks, and from then on it has no old target
  have tidy : ∀ f : Team' l, ∀ t ≥ B, t ≤ C → Tidy (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t))
      (placesAt r α c t l) (aimsAt r α c t l) f := by
    intro f t ht htC
    obtain ⟨v, v', av, vv, vB, hv, -⟩ := hB.2 f.1
    have key : ∀ t, v + 1 ≤ t → t ≤ C → Tidy (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t))
        (placesAt r α c t l) (aimsAt r α c t l) f := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro hh
        obtain ⟨h1, h3, h4⟩ := good v av (by omega)
        obtain ⟨hc, hl, -⟩ := hR v av
        obtain ⟨e1, -, e3, Q, σ, z, -, hQ, hs, hTo⟩ := look_sign hδ hr h5 h2 (fr v av) hv
        rw [e1]
        exact tidy_look ho hn hle hc hl h4 (hno v av (by omega)).2 hq h1 h3 f (e3 l (Ne.symm f.2)) hQ hs hTo
      | succ t ht ih =>
        intro hh
        obtain ⟨h1, h3, h4⟩ := good t (by omega) (by omega)
        obtain ⟨hc, hl, hE⟩ := hR t (by omega)
        exact tidy_next ho hn hle hc h2 w.2.2.2 hl h4 (hno t (by omega) (by omega)).2 hq h1 h3 hE (stay (t + 1) (by omega) hh) (ih (by omega))
    exact key t (by omega) htC
  -- in the second epoch the leader looks
  obtain ⟨v, v', Bv, vv, vC, hv, -⟩ := hB'.2 l
  have av : a ≤ v := by omega
  obtain ⟨h1, h3, h4⟩ := good v av (by omega)
  obtain ⟨hc, hl, -⟩ := hR v av
  obtain ⟨e1, hy, e3, Q, σ, z, -, hQ, hs, hTo⟩ := look_sign hδ hr h5 h2 (fr v av) hv
  have hF := (hno v av (by omega)).2
  have hS := (good_look ho hn hle hc h2 w.2.2.2 hl h4 hF h1 h3 hy e3 hQ hs hTo).resolve_right fun h => by
    rw [← e1] at h
    exact stay (v + 1) (by omega) (by omega) h
  obtain ⟨hα, e', he⟩ := fr v av
  have hcy : Cells (aimsAt r α c v) e := by
    have : e' = e := by
      refine Equiv.ext fun j => Fin.ext ?_
      rcases inner_or h5 hc j with hj | ⟨b, hj⟩
      · have q1 := inner_at h5 hc hj
        have q2 := inner_at (e := e') h5 (fun j => (he j).1) hj
        have : ((e' j : ℕ) : ℝ) = (e j : ℕ) := by linarith
        exact_mod_cast this
      · have q1 := ((lead_iff h5 hc).1 hj).2
        have q2 := ((lead_iff (e := e') h5 fun j => (he j).1).1 hj).2
        have : ((e' j : ℕ) : ℝ) = (e j : ℕ) := by linarith
        exact_mod_cast this
    rw [← this]; exact fun j => (he j).2
  obtain ⟨hN', hI⟩ := tidy_order ho hn hle hc hcy h2 w.2.2.2 hl h1.base.yx h1.base.xZ hy (sees_fit hS) fun f => tidy f v Bv (by omega)
  refine (hno v av (by omega)).1 ⟨.inl ((Six.Service.clean_iff h5 h2 w.2.2.2).2 ⟨fr v av, fun b l' hl' => ?_, Z, hI⟩), SevenRow.close_of fun i => ?_⟩
  · have hl' : Leads (placesAt r α c v) b l' := hl'
    obtain rfl := (base_odd ho).1 hl'.1
    obtain rfl := lead_one h5 hc hl' hl
    exact hN'
  · have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    by_cases hi : i = l
    · subst hi
      have a1 := (h3.high h1.base).1
      obtain ⟨g, u, u', -, hu, -, hr, -⟩ := h3
      have a3 := (hr.box ((geo ho hn w.1.col hle).rank g).1 ((geo ho hn w.1.col hle).rank g).2 hu.1 hu.2).1
      rw [hy]
      exact ⟨by linarith, le_rfl, a3.trans h1.base.high⟩
    · obtain ⟨q1, q2, q3⟩ := sec_foll ho hn hle hl h1 i ((inner_ne ho h5 hc hl).2 hi)
      exact ⟨by linarith, q2, q3⟩

/-- **After a call of a follower at distance 3 or more the start is over in time**, for odd `n ≥ 7`: within `93` times `epochs` epochs the
start is over near the row, or a view of the final phase occurs.  Up to the call, no break is complete and no view of the final phase occurs. -/
theorem far_call_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hO : Open r α c s (a + 1)) (hC : FarCall r α c ρ a)
    (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hT : r.EpochsBetween (93 * epochs δ w.1) a T) :
    ∃ u, a ≤ u ∧ u ≤ T ∧ (SevenSideEnds.Done r α c ρ u ∨ FinX w.1.col (placesAt r α c u)) := by
  obtain ⟨hE, hN⟩ := SevenRowRest.budget hδ hFr.1 (by omega) hsp
  obtain ⟨e, l, hle, h1, h3⟩ := run_stage hδ hr ho hn h2 hFr hD
  obtain ⟨Z, hZ⟩ := h3 a ha (hO.sub (Nat.le_succ a))
  obtain ⟨hc, hl, hEv⟩ := h1 a ha
  obtain ⟨hW, hF⟩ := hO a ha (Nat.lt_succ_self a)
  exact second_ends hδ hr ho hn h2 hle (p2_frame δ hδ w r hr (by omega) h2 α c s hFr a ha) (fun t ht => h1 t (by omega))
    (far_stage hδ ho hn hFr.1 hle hc hl hEv hW hF hZ hC) hN (epochs_fewer hT (by omega))

/-- **The way of the leader ends, also when no follower is left at the height**, for odd `n ≥ 7`.  After a call of a follower at distance 3 or
more, let the leader look at time `b` without a good view.  Then within `91` times `epochs` epochs the break is settled near the row; or a view
of the final phase occurs while the leader is still on the middle column.  The run is open up to this look, not beyond. -/
theorem way_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hab : a ≤ b)
    (hO : Open r α c s (b + 1)) {l : Fin w.1.n} (hl : Leads (placesAt r α c b) 0 l) (hb : r.Looks b l) (hno : ¬ Sees r α c b l)
    (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hT : r.EpochsBetween (91 * epochs δ w.1) (b + 1) T) :
    ∃ u, b < u ∧ u ≤ T ∧ (Settled (placesAt r α c u) (aimsAt r α c u) ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ ∨
      FinX w.1.col (placesAt r α c u) ∧ (placesAt r α c u l).1 = 0) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨hE, hN⟩ := SevenRowRest.budget hδ hFr.1 h5 hsp
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c s hFr
  obtain ⟨e, l', hle, h1, h3⟩ := run_stage hδ hr ho hn h2 hFr hD
  obtain ⟨Z, hZ⟩ := h3 a ha (hO.sub (by omega))
  obtain ⟨hc, hl', hEv⟩ := h1 a ha
  obtain rfl := lead_one h5 (h1 b (by omega)).1 hl (h1 b (by omega)).2.1
  obtain ⟨hW, hF⟩ := hO a ha (by omega)
  have two : ∀ t ≥ a, t ≤ b →
      (Sec (geo ho hn w.1.col hle) ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) ∧
        (geo ho hn w.1.col hle).Good Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l)) ∨
      Away ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => far_stage hδ ho hn hFr.1 hle hc hl' hEv hW hF hZ hC
    | succ t ht ih =>
      intro hh
      obtain ⟨hW, hF⟩ := hO t (by omega) (by omega)
      obtain ⟨hc, hl, hE⟩ := h1 t (by omega)
      have hc' := (h1 (t + 1) (by omega)).1
      rcases ih (by omega) with ⟨k1, k2⟩ | k
      · exact good_next ho hn hle hc hc' h2 w.2.2.2 hl hW hF hq k1 k2 hE
      · exact .inr (away_next ho hn hle hc hc' hl hW (fun _ => hF) hq k hE)
  have away : Away ho hn w.1.col hle ρ Z (placesAt r α c (b + 1)) (aimsAt r α c (b + 1)) := by
    obtain ⟨hW, hF⟩ := hO b (by omega) (Nat.lt_succ_self b)
    obtain ⟨hc, hl, hE⟩ := h1 b (by omega)
    rcases two b hab le_rfl with ⟨k1, k2⟩ | k
    · obtain ⟨e1, hy, e3, Q, σ, z, -, hQ, hs, hTo⟩ := look_sign hδ hr h5 h2 (fr b (by omega)) hb
      rw [e1]
      refine (good_look ho hn hle hc h2 w.2.2.2 hl hW hF k1 k2 hy e3 hQ hs hTo).resolve_left fun hS => hno ?_
      exact fit_views ho hn hle hc h2 w.2.2.2 hl (sees_fit hS)
    · exact away_next ho hn hle hc (h1 (b + 1) (by omega)).1 hl hW (fun _ => hF) hq k hE
  obtain ⟨u, bu, uT, hu⟩ := away_ends hδ hr ho hn h2 hle (fr (b + 1) (by omega)) (fun t ht => h1 t (by omega)) away hN
    (epochs_fewer hT (by omega))
  exact ⟨u, by omega, uT, hu.imp (fun ⟨k1, k2⟩ => ⟨k1, k2.close ho h5 (h1 u (by omega)).1⟩) id⟩

end runs

end SevenHeightBreak

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
