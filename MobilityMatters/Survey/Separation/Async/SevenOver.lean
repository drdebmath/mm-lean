module

public import MobilityMatters.Survey.Separation.Async.SevenService
public import MobilityMatters.Survey.Separation.Async.FiveBreak

@[expose] public section

/-!
# Seventh revision for `separation/async`: from the end of the start to a clean state

Hub task 7165.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, on p. 187: one event in folded grid units, in any frame | `SevenOver.unit_event` | PROVED |
| ours: a firm settled break becomes a homecoming in `2 E` epochs | `SevenOver.firm_ends` | PROVED |
| ours: a homecoming with no pending move across the middle base becomes a clean state in `E` epochs | `SevenOver.coming_ends` | PROVED |
| ours: every homecoming for even `n` | `SevenOver.homing_clean_even` | PROVED |
| ours: in a run every settled break is firm, and no pending move of a homecoming crosses the middle base | `SevenOver.OverFirm` | STATED ONLY, not searched |
| ours, S7: from the end of the start to a clean state, `C = 3` | `SevenOver.overClean_of : OverFirm → OverClean` | PROVED (CONDITIONAL: `OverFirm`) |
| ours, S7 without a hypothesis | `OverClean` | **OPEN**: neither proved nor refuted here |

## Why there is a hypothesis

`Settled` and `Homing` speak about places and targets only, and allow more than a run seems to reach (by hand, no Lean
statement):

* `Settled` allows a follower that stands exactly on `h - 1/10` and still has an old target **above** it.  Then the places
  can be a homecoming for a moment, a leader goes to its base, the follower rises, and the leader breaks again,
  `2 κ + 2` units deep.  `OverClean` counts epochs by the spread `E` only, which does not bound `κ`.
* `Settled` allows a leader with an old target **below** the other waiting leader; the same can happen.
* `Homing` allows, for odd `n`, a leader with a target on the **other side** of the middle base: such a move leaves the home
  line.

So a proof of `OverClean` must use that the state is reached by a run.  `Firm` and `Coming` are the two states without these
moves; every event keeps them (`firm_step`, `coming_step`), and `OverFirm` is what this route leaves open.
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

namespace SevenOver

open Settle (Cells lead_iff same_lead inner_iff same_inner inner_at inner_or lead_one lead_ex inner_ex)
open Six.Service (sqDist sqDist_spot fold_sub)

/-! ## The distance outside a base -/

theorem offs_self (b : ℝ) : offs b b = 0 := by
  unfold offs
  split_ifs with h
  · rw [h, abs_zero]
  · ring

theorem offs_abs (b u : ℝ) : |offs b u| = |u - b| := by
  unfold offs
  split_ifs with h
  · rw [h, abs_abs, sub_zero]
  · rcases lt_or_gt_of_ne h with h | h
    · rw [Real.sign_of_neg h, abs_mul]; norm_num
    · rw [Real.sign_of_pos h, one_mul]

theorem offs_zero {b u : ℝ} (h : offs b u = 0) : u = b := by
  have := offs_abs b u
  rw [h, abs_zero] at this
  linarith [abs_eq_zero.1 this.symm]

/-- On a way that does not cross the middle base the distance is linear. -/
theorem offs_mix {b u v β : ℝ} (hs : b = 0 → 0 ≤ u * v) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    offs b (u + β * (v - u)) = offs b u + β * (offs b v - offs b u) := by
  unfold offs
  split_ifs with h
  · have e : u + β * (v - u) = (1 - β) * u + β * v := by ring
    rcases mul_nonneg_iff.1 (hs h) with ⟨a, a'⟩ | ⟨a, a'⟩
    · have : 0 ≤ u + β * (v - u) := by
        rw [e]; exact add_nonneg (mul_nonneg (by linarith) a) (mul_nonneg h0 a')
      rw [abs_of_nonneg a, abs_of_nonneg a', abs_of_nonneg this]
    · have : u + β * (v - u) ≤ 0 := by
        rw [e]
        have h2 := mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 a)
        have h3 := mul_nonneg h0 (neg_nonneg.2 a')
        linarith
      rw [abs_of_nonpos a, abs_of_nonpos a', abs_of_nonpos this]; ring
  · ring

theorem not_near_of_offs {b u : ℝ} (h : offs b u = 2 / 5) : ¬ Near u b := by
  intro hN
  have hN : |u - b| < 1 / 3 := hN
  rw [← offs_abs, h, abs_of_pos (by norm_num)] at hN
  norm_num at hN

/-! ## The states, in folded units -/

section states

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {H h μ v : ℝ}

/-- The places are a homecoming to the row `H`. -/
def HomeX (x : Fin n → ℝ × ℝ) (H : ℝ) : Prop :=
  (∀ f, Inner n (x f).1 → (x f).2 = H) ∧
  (∀ b l, Leads x b l → (0 ≤ offs b (x l).1 ∧ offs b (x l).1 ≤ 2 / 5) ∧ (x l).2 = H + offs b (x l).1 / 4) ∧
  ∃ b l, Leads x b l ∧ (x l).1 ≠ b

/-- The places are a complete break at the height `h`. -/
def WaitX (x : Fin n → ℝ × ℝ) (h : ℝ) : Prop :=
  (∀ b l, Leads x b l → offs b (x l).1 = 2 / 5 ∧ (x l).2 = h) ∧ ∀ f, Inner n (x f).1 → h - 1 / 10 ≤ (x f).2

theorem homeAt_iff {S : Finset (ℝ × ℝ)} (hS : ∀ p, p ∈ S ↔ ∃ j, p = ((x j).1, (x j).2 - v)) :
    HomeAt n S H ↔ HomeX x (H + v) := by
  constructor
  · rintro ⟨h1, h2, p, hp, b, hb, hw, hne⟩
    refine ⟨fun f hf => ?_, fun b l hl => ?_, ?_⟩
    · have : (x f).2 - v = H := h1 _ ((hS _).2 ⟨f, rfl⟩) hf
      linarith
    · obtain ⟨a, a'⟩ := h2 _ ((hS _).2 ⟨l, rfl⟩) b hl.1 hl.2
      have a' : (x l).2 - v = H + offs b (x l).1 / 4 := a'
      exact ⟨a, by linarith⟩
    · obtain ⟨j, rfl⟩ := (hS p).1 hp
      exact ⟨b, j, ⟨hb, hw⟩, hne⟩
  · rintro ⟨h1, h2, b, l, hl, hne⟩
    refine ⟨fun p hp hf => ?_, fun p hp b hb hw => ?_, _, (hS _).2 ⟨l, rfl⟩, b, hl.1, hl.2, hne⟩
    · obtain ⟨j, rfl⟩ := (hS p).1 hp
      have := h1 j hf
      show (x j).2 - v = H; linarith
    · obtain ⟨j, rfl⟩ := (hS p).1 hp
      obtain ⟨a, a'⟩ := h2 b j ⟨hb, hw⟩
      refine ⟨a, ?_⟩
      show (x j).2 - v = H + offs b (x j).1 / 4; linarith

theorem waitAt_iff {S : Finset (ℝ × ℝ)} (hS : ∀ p, p ∈ S ↔ ∃ j, p = ((x j).1, (x j).2 - v)) :
    WaitAt n S h ↔ WaitX x (h + v) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b l hl => ?_, fun f hf => ?_⟩
    · obtain ⟨a, a'⟩ := h1 _ ((hS _).2 ⟨l, rfl⟩) b hl.1 hl.2
      have a' : (x l).2 - v = h := a'
      exact ⟨a, by linarith⟩
    · have : h - 1 / 10 ≤ (x f).2 - v := h2 _ ((hS _).2 ⟨f, rfl⟩) hf
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp b hb hw => ?_, fun p hp hf => ?_⟩
    · obtain ⟨j, rfl⟩ := (hS p).1 hp
      obtain ⟨a, a'⟩ := h1 b j ⟨hb, hw⟩
      refine ⟨a, ?_⟩
      show (x j).2 - v = h; linarith
    · obtain ⟨j, rfl⟩ := (hS p).1 hp
      have := h2 j hf
      show h - 1 / 10 ≤ (x j).2 - v; linarith

/-- **A firm settled break**: the leaders wait `2/5` outside their bases, `μ` is the height of the lowest one, targets of
leaders are between `μ` and their places, and no follower that is on `μ - 1/10` has a target elsewhere. -/
structure Firm (x y : Fin n → ℝ × ℝ) (μ : ℝ) : Prop where
  lead : ∀ b l, Leads x b l → offs b (x l).1 = 2 / 5 ∧ (y l).1 = (x l).1 ∧ μ ≤ (y l).2 ∧ (y l).2 ≤ (x l).2
  low : ∃ b l, Leads x b l ∧ (x l).2 = μ
  foll : ∀ f, Inner n (x f).1 → (μ - 1 / 10 ≤ (x f).2 ∧ μ - 1 / 10 ≤ (y f).2) ∧
    ((x f).2 = μ - 1 / 10 → (y f).2 = μ - 1 / 10)

/-- **A homecoming in which no pending move crosses the middle base**; the leaders may already be at home. -/
structure Coming (x y : Fin n → ℝ × ℝ) (H : ℝ) : Prop where
  foll : ∀ f, Inner n (x f).1 → (x f).2 = H ∧ (y f).2 = H
  lead : ∀ b l, Leads x b l → (0 ≤ offs b (y l).1 ∧ offs b (y l).1 ≤ offs b (x l).1 ∧ offs b (x l).1 ≤ 2 / 5) ∧
    ((x l).2 = H + offs b (x l).1 / 4 ∧ (y l).2 = H + offs b (y l).1 / 4) ∧ (b = 0 → 0 ≤ (x l).1 * (y l).1)

/-- A firm break whose places are a homecoming is one. -/
theorem Firm.coming (hF : Firm x y μ) (hH : HomeX x H) : Coming x y H := by
  obtain ⟨b₀, l₀, hl₀, e₀⟩ := hF.low
  have hμ : μ = H + 1 / 10 := by
    have := (hH.2.1 b₀ l₀ hl₀).2
    rw [(hF.lead b₀ l₀ hl₀).1] at this
    linarith
  refine ⟨fun f hf => ?_, fun b l hl => ?_⟩
  · have h1 := hH.1 f hf
    exact ⟨h1, by rw [(hF.foll f hf).2 (by rw [h1, hμ]; ring), hμ]; ring⟩
  · obtain ⟨a, a1, a2, a3⟩ := hF.lead b l hl
    have h1 := (hH.2.1 b l hl).2
    rw [a1, a]
    rw [a] at h1
    exact ⟨⟨by norm_num, le_rfl, le_rfl⟩, ⟨h1, by linarith⟩, fun _ => mul_self_nonneg _⟩

/-- A homecoming in the sense of `Homing` is `Coming` if no target is on the other side of the middle base. -/
theorem coming_of_homing (hh : Homing x y) (hs : ∀ l, Leads x 0 l → 0 ≤ (x l).1 * (y l).1) : ∃ H, Coming x y H := by
  obtain ⟨H, h1, h2, h3⟩ := hh
  have h1 := (homeAt_iff (v := 0) (x := x) (fun p => by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨j, by rw [sub_zero]⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ _, by rw [sub_zero]⟩)).1 h1
  rw [add_zero] at h1
  refine ⟨H, fun f hf => ⟨h1.1 f hf, h2 f hf⟩, fun b l hl => ?_⟩
  obtain ⟨⟨a, a'⟩, a''⟩ := h1.2.1 b l hl
  obtain ⟨⟨c, c'⟩, c''⟩ := h3 b l hl
  exact ⟨⟨c, c', a'⟩, ⟨a'', c''⟩, fun hb => hs l (hb ▸ hl)⟩

/-! ## The destinations -/

theorem view_pts {col : Fin n → Fin m} {i : Fin n} {Q : GridView m} (hQ : Sight (lower (x i).2 x) col i Q)
    (p : ℝ × ℝ) : p ∈ pts Q (x i).1 ↔ ∃ j, p = ((x j).1, (x j).2 - (x i).2) := by
  rw [mem_pts]
  constructor
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨i, by rw [sub_self]⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; left; rw [sub_self]
    · exact .inr ⟨_, hQ.mem hj, rfl⟩

/-- **Destinations in a homecoming**: leaders go home, followers stay. -/
theorem coming_dest (hn : 5 ≤ n) (hc : Cells x e) (hH : HomeX x H) {col : Fin n → Fin m} {K : Finset (Fin m)} {σ : ℝ}
    {i : Fin n} {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n K Q (x i).1 s) :
    (∀ b, Leads x b i → s = (b, H - (x i).2)) ∧ (Inner n (x i).1 → s = ((x i).1, 0)) := by
  have hv := view_pts hQ
  rcases hs with ⟨-, H', hH', h⟩ | ⟨h, -⟩
  swap
  · exact absurd ⟨H - (x i).2, (homeAt_iff hv).2 (by rwa [sub_add_cancel])⟩ h
  have h1 := (homeAt_iff hv).1 hH'
  obtain ⟨f, hf⟩ := inner_ex hn hc
  have e1 : H' = H - (x i).2 := by linarith [h1.1 f hf, hH.1 f hf]
  subst e1
  rcases h with ⟨hi, h⟩ | ⟨hi, b, hb, hw, h⟩
  · exact ⟨fun b hl => absurd hl.2 (hi b hl.1), fun _ => h⟩
  · exact ⟨fun b' hl => by rw [wide_unique hn hl.1 hb hl.2 hw]; exact h, fun h' => absurd h' hi⟩

/-- **Destinations in a firm break**: a leader goes down to the lowest leader, a follower stays until all leaders are on one
height `μ`, and then goes to `μ - 1/10`. -/
theorem firm_dest (hn : 5 ≤ n) (hc : Cells x e) (hF : Firm x y μ) (hno : ¬ ∃ H, HomeX x H) {col : Fin n → Fin m}
    {K : Finset (Fin m)} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n K Q (x i).1 s) :
    (∀ b, Leads x b i → s = ((x i).1, μ - (x i).2)) ∧
    (Inner n (x i).1 → (s = ((x i).1, 0) ∧ ¬ ∀ b l, Leads x b l → (x l).2 = μ) ∨
      s = ((x i).1, μ - 1 / 10 - (x i).2)) := by
  have hv := view_pts hQ
  obtain ⟨b₀, l₀, hl₀, e₀⟩ := hF.low
  have low : ∀ b l, Leads x b l → μ ≤ (x l).2 := fun b l hl => by
    obtain ⟨-, -, a, a'⟩ := hF.lead b l hl; linarith
  rcases hs with ⟨⟨H', h⟩, -⟩ | ⟨-, ⟨-, h', hW, h⟩ | ⟨hW, h⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 h⟩ hno
  · have hW := (waitAt_iff hv).1 hW
    have e1 : h' = μ - (x i).2 := by linarith [(hW.1 b₀ l₀ hl₀).2]
    subst e1
    rcases h with ⟨hi, h⟩ | ⟨hi, h⟩
    · exact ⟨fun b hl => absurd hl.2 (hi b hl.1), fun _ => .inr (by rw [h]; congr 1; ring)⟩
    · refine ⟨fun b hl => ?_, fun h' => absurd h' hi⟩
      have := (hW.1 b i hl).2
      rw [h, show μ - (x i).2 = 0 by linarith]
  rcases h with ⟨hi, h⟩ | ⟨hi, b, hb, hw, h⟩
  · refine ⟨fun b hl => absurd hl.2 (hi b hl.1), fun _ => .inl ?_⟩
    have hne : l₀ ≠ i := fun h => hi b₀ hl₀.1 (h ▸ hl₀.2)
    rcases h with ⟨⟨c, -, f, -, hS⟩, -⟩ | ⟨-, h⟩
    · exfalso
      have hm := Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
        (Finset.mem_insert_of_mem (b := (((x i).1, 0), c)) (hQ.mem hne))
      exact not_near_of_offs (hF.lead b₀ l₀ hl₀).1 (hS.1 b₀ hl₀.1 _ hm hl₀.2).1
    · refine ⟨h, fun hall => hW ⟨μ - (x i).2, (waitAt_iff hv).2 ?_⟩⟩
      rw [sub_add_cancel]
      exact ⟨fun b l hl => ⟨(hF.lead b l hl).1, hall b l hl⟩, fun f hf => (hF.foll f hf).1.1⟩
  refine ⟨fun b' hl => ?_, fun h' => absurd h' hi⟩
  have hl : Leads x b i := ⟨hb, hw⟩
  have ho := (hF.lead b i hl).1
  rcases h with ⟨⟨c, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hf, hw1⟩, -⟩, hB⟩
  · exact absurd (hS.1 b hb _ (Finset.mem_insert_self _ _) hw).1 (not_near_of_offs ho)
  obtain ⟨h1, h2⟩ := tidy_inner hn hq hf
  obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
  have hwb : μ - 1 / 10 - (x i).2 ≤ w := by
    have := (hF.foll j h2).1.1
    have e1 : (x j).2 - (x i).2 = w := hw1
    linarith
  -- a leader above `μ` has another base than the lowest one
  have other : μ < (x i).2 → b₀ ≠ b ∧ l₀ ≠ i := fun hlt => by
    have : l₀ ≠ i := fun h => by rw [h] at e₀; linarith
    exact ⟨fun h => this (lead_one hn hc (h ▸ hl₀) hl), this⟩
  have at_low : (¬ ∃ l ∈ Q, WaitLow n b w l) → (x i).2 = μ := fun hnl => by
    by_contra hne
    have hlt : μ < (x i).2 := lt_of_le_of_ne (low b i hl) (Ne.symm hne)
    obtain ⟨a, a'⟩ := other hlt
    refine hnl ⟨_, hQ.mem a', b₀, hl₀.1, a, hl₀.2, (hF.lead b₀ l₀ hl₀).1, ?_, ?_⟩
    · show (x l₀).2 - (x i).2 < 0; linarith
    · show (x l₀).2 - (x i).2 ≤ w + 1 / 10; linarith
  rcases hB with ⟨-, ⟨-, l, hl', ⟨b₁, hb₁, hne, hw₁, -, hlt, -⟩, rfl⟩ | ⟨hnl, ⟨-, rfl⟩ | ⟨h0, -⟩⟩⟩ | ⟨h0, -⟩
  · obtain ⟨j', -, rfl⟩ := (hQ l).1 hl'
    have hlt : (x j').2 - (x i).2 < 0 := hlt
    have hl₁ : Leads x b₁ j' := ⟨hb₁, hw₁⟩
    obtain ⟨a, -⟩ := other (by linarith [low b₁ j' hl₁])
    obtain rfl := base_third hb hl₀.1 hb₁ a hne
    obtain rfl := lead_one hn hc hl₀ hl₁
    show ((x i).1, (x l₀).2 - (x i).2) = _
    rw [e₀]
  · rw [at_low hnl, sub_self]
  · exact absurd (by linarith [at_low hnl]) h0
  · exact absurd ho h0

/-! ## The moves -/

theorem part_fst (a b : ℝ × ℝ) (β : ℝ) : (partWay a b β).1 = a.1 + β * (b.1 - a.1) := rfl
theorem part_snd (a b : ℝ × ℝ) (β : ℝ) : (partWay a b β).2 = a.2 + β * (b.2 - a.2) := rfl

/-- A pending move keeps a firm break. -/
theorem firm_move (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (hF : Firm x y μ) {i : Fin n} {β : ℝ} (b0 : 0 ≤ β)
    (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) : Firm x' y μ := by
  refine ⟨fun b l hl => ?_, ?_, fun f hf => ?_⟩
  · have hl := same_lead hn hc' hc hl
    obtain ⟨a, a1, a2, a3⟩ := hF.lead b l hl
    by_cases hj : l = i
    · subst hj
      have e1 : (x' l).1 = (x l).1 := by rw [hi, part_fst, a1]; ring
      rw [e1]
      refine ⟨a, a1, a2, ?_⟩
      rw [hi, part_snd]; nlinarith
    · rw [hne l hj]; exact ⟨a, a1, a2, a3⟩
  · obtain ⟨b, l, hl, h1⟩ := hF.low
    refine ⟨b, l, same_lead hn hc hc' hl, ?_⟩
    by_cases hj : l = i
    · subst hj
      obtain ⟨-, -, a2, a3⟩ := hF.lead b l hl
      rw [hi, part_snd, show (y l).2 = (x l).2 by linarith, h1]; ring
    · rw [hne l hj, h1]
  · have hf := same_inner hn hc' hc hf
    obtain ⟨⟨a, a1⟩, a2⟩ := hF.foll f hf
    by_cases hj : f = i
    · subst hj
      refine ⟨⟨?_, a1⟩, fun h => ?_⟩
      · rw [hi, part_snd]
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a), mul_nonneg b0 (sub_nonneg.2 a1)]
      · rw [hi, part_snd] at h
        by_contra hy
        have hx : (x f).2 ≠ μ - 1 / 10 := fun h => hy (a2 h)
        have p1 : 0 < (x f).2 - (μ - 1 / 10) := sub_pos.2 (lt_of_le_of_ne a (Ne.symm hx))
        have p2 : 0 < (y f).2 - (μ - 1 / 10) := sub_pos.2 (lt_of_le_of_ne a1 (Ne.symm hy))
        have e1 : (1 - β) * ((x f).2 - (μ - 1 / 10)) + β * ((y f).2 - (μ - 1 / 10)) = 0 := by linarith
        have q1 := mul_nonneg (sub_nonneg.2 b1) p1.le
        have q2 := mul_nonneg b0 p2.le
        rcases eq_or_lt_of_le b0 with h0 | h0
        · rw [← h0] at e1; linarith
        · linarith [mul_pos h0 p2]
    · rw [hne f hj]; exact ⟨⟨a, a1⟩, a2⟩

/-- A pending move keeps a homecoming. -/
theorem coming_move (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (hF : Coming x y H) {i : Fin n} {β : ℝ}
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    Coming x' y H := by
  refine ⟨fun f hf => ?_, fun b l hl => ?_⟩
  · have hf := same_inner hn hc' hc hf
    obtain ⟨a, a1⟩ := hF.foll f hf
    by_cases hj : f = i
    · subst hj; refine ⟨?_, a1⟩; rw [hi, part_snd, a, a1]; ring
    · rw [hne f hj]; exact ⟨a, a1⟩
  · have hl := same_lead hn hc' hc hl
    obtain ⟨⟨a, a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hF.lead b l hl
    by_cases hj : l = i
    · subst hj
      have e1 : offs b (x' l).1 = offs b (x l).1 + β * (offs b (y l).1 - offs b (x l).1) := by
        rw [hi, part_fst, offs_mix a5 b0 b1]
      refine ⟨⟨a, ?_, ?_⟩, ⟨?_, a4⟩, fun hb => ?_⟩
      · rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
      · rw [e1]; nlinarith [mul_nonneg b0 (sub_nonneg.2 a1)]
      · rw [e1, hi, part_snd, a3, a4]; ring
      · rw [hi, part_fst]
        have h1 := mul_nonneg (sub_nonneg.2 b1) (a5 hb)
        have h2 := mul_nonneg b0 (mul_self_nonneg (y l).1)
        nlinarith
    · rw [hne l hj]; exact ⟨⟨a, a1, a2⟩, ⟨a3, a4⟩, a5⟩

/-- The new target of robot `i`, on the way to the destination `s` (a height from the robot), is at least the least move `q`
away, or it is the destination. -/
def Toward (q : ℝ) (a z s : ℝ × ℝ) : Prop :=
  ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay a (s.1, s.2 + a.2) β ∧ (β = 1 ∨ q ^ 2 ≤ sqDist a z)

/-- A vertical destination that is not above: the target is not above, not below it, and `q` lower or there. -/
theorem Toward.vert {q k : ℝ} {a z : ℝ × ℝ} (hq : 0 ≤ q) (h : Toward q a z (a.1, k - a.2)) (hk : k ≤ a.2) :
    z.1 = a.1 ∧ k ≤ z.2 ∧ z.2 ≤ a.2 ∧ z.2 - k ≤ max 0 (a.2 - k - q) := by
  obtain ⟨β, b0, b1, rfl, hd⟩ := h
  have e1 : (partWay a (a.1, k - a.2 + a.2) β).1 = a.1 := by rw [part_fst]; ring
  have e2 : (partWay a (a.1, k - a.2 + a.2) β).2 = a.2 - β * (a.2 - k) := by rw [part_snd]; ring
  have p1 := mul_nonneg b0 (sub_nonneg.2 hk)
  have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hk)
  rw [e1, e2]
  refine ⟨rfl, by linarith, by linarith, ?_⟩
  rcases hd with rfl | hd
  · exact le_max_of_le_left (by linarith)
  · unfold sqDist at hd
    rw [e1, e2] at hd
    have hd : q ^ 2 ≤ (β * (a.2 - k)) ^ 2 := by nlinarith
    exact le_max_of_le_right (by linarith [(sq_le_sq₀ hq p1).1 hd])

/-- A *Look* keeps a firm break. -/
theorem firm_look {q : ℝ} (hq : 0 ≤ q) (hn : 5 ≤ n) (hc : Cells x e) (hF : Firm x y μ) (hno : ¬ ∃ H, HomeX x H)
    {col : Fin n → Fin m} {K : Finset (Fin m)} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n K Q (x i).1 s) (hT : Toward q (x i) (y' i) s)
    (hne : ∀ j, j ≠ i → y' j = y j) : Firm x y' μ := by
  obtain ⟨d1, d2⟩ := firm_dest hn hc hF hno hQ hs
  refine ⟨fun b l hl => ?_, hF.low, fun f hf => ?_⟩
  · obtain ⟨a, a1, a2, a3⟩ := hF.lead b l hl
    by_cases hj : l = i
    · subst hj
      rw [d1 b hl] at hT
      obtain ⟨c1, c2, c3, -⟩ := hT.vert hq (by linarith)
      exact ⟨a, c1, c2, c3⟩
    · rw [hne l hj]; exact ⟨a, a1, a2, a3⟩
  · obtain ⟨⟨a, a1⟩, a2⟩ := hF.foll f hf
    by_cases hj : f = i
    · subst hj
      rcases d2 hf with ⟨rfl, -⟩ | rfl
      · obtain ⟨c1, c2, c3, -⟩ := Toward.vert (k := (x f).2) hq (by rwa [sub_self]) le_rfl
        exact ⟨⟨a, by linarith⟩, fun h => by linarith⟩
      · obtain ⟨c1, c2, c3, -⟩ := hT.vert hq a
        exact ⟨⟨a, c2⟩, fun h => by linarith⟩
    · rw [hne f hj]; exact ⟨⟨a, a1⟩, a2⟩

/-- The home line: the target of a leader that goes home. -/
theorem Toward.home {q b : ℝ} {a z : ℝ × ℝ} (hq : 0 ≤ q) (h : Toward q a z (b, H - a.2)) (h0 : 0 ≤ offs b a.1)
    (ha : a.2 = H + offs b a.1 / 4) :
    (0 ≤ offs b z.1 ∧ offs b z.1 ≤ offs b a.1) ∧ z.2 = H + offs b z.1 / 4 ∧ (b = 0 → 0 ≤ a.1 * z.1) ∧
      offs b z.1 ≤ max 0 (offs b a.1 - q / 2) := by
  obtain ⟨β, b0, b1, rfl, hd⟩ := h
  have hs : b = 0 → 0 ≤ a.1 * b := fun h => by rw [h, mul_zero]
  have e1 : offs b (partWay a (b, H - a.2 + a.2) β).1 = offs b a.1 - β * offs b a.1 := by
    rw [part_fst, offs_mix hs b0 b1, offs_self]; ring
  have e2 : (partWay a (b, H - a.2 + a.2) β).2 = a.2 + β * (H - a.2) := by rw [part_snd]; ring
  have p1 := mul_nonneg b0 h0
  have p2 := mul_nonneg (sub_nonneg.2 b1) h0
  rw [e1, e2]
  refine ⟨⟨by linarith, by linarith⟩, by rw [ha]; ring, fun h => ?_, ?_⟩
  · rw [part_fst, h]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg a.1)]
  rcases hd with rfl | hd
  · exact le_max_of_le_left (by linarith)
  · refine le_max_of_le_right ?_
    unfold sqDist at hd
    rw [e2, part_fst] at hd
    have o2 : (a.1 - b) ^ 2 = offs b a.1 ^ 2 := by rw [← sq_abs, ← offs_abs, sq_abs]
    have hd : q ^ 2 ≤ β ^ 2 * (a.1 - b) ^ 2 + β ^ 2 * (H - a.2) ^ 2 := by
      refine hd.trans (le_of_eq ?_); ring
    rw [o2, show H - a.2 = -(offs b a.1 / 4) by linarith] at hd
    have hd : (q / 2) ^ 2 ≤ (β * offs b a.1) ^ 2 := by nlinarith [sq_nonneg (β * offs b a.1)]
    linarith [(sq_le_sq₀ (by linarith) p1).1 hd]

/-- A *Look* keeps a homecoming. -/
theorem coming_look {q : ℝ} (hq : 0 ≤ q) (hn : 5 ≤ n) (hc : Cells x e) (hF : Coming x y H) (hH : HomeX x H)
    {col : Fin n → Fin m} {K : Finset (Fin m)} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n K Q (x i).1 s) (hT : Toward q (x i) (y' i) s)
    (hne : ∀ j, j ≠ i → y' j = y j) : Coming x y' H := by
  obtain ⟨d1, d2⟩ := coming_dest hn hc hH hQ hs
  refine ⟨fun f hf => ?_, fun b l hl => ?_⟩
  · obtain ⟨a, a1⟩ := hF.foll f hf
    by_cases hj : f = i
    · subst hj
      rw [d2 hf] at hT
      obtain ⟨c1, c2, c3, -⟩ := Toward.vert (k := (x f).2) hq (by rwa [sub_self]) le_rfl
      exact ⟨a, by linarith⟩
    · rw [hne f hj]; exact ⟨a, a1⟩
  · obtain ⟨⟨a, a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hF.lead b l hl
    by_cases hj : l = i
    · subst hj
      rw [d1 b hl] at hT
      obtain ⟨⟨c1, c2⟩, c3, c4, -⟩ := hT.home hq (by linarith) a3
      exact ⟨⟨c1, c2, a2⟩, ⟨a3, c3⟩, c4⟩
    · rw [hne l hj]; exact ⟨⟨a, a1, a2⟩, ⟨a3, a4⟩, a5⟩

end states

/-! ## One event of a run, in folded units -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- Robot `i` looks at time `t`: places stay, and its new target is on the way to a destination of the grid rules. -/
def Looking (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (i : Fin w.1.n) : Prop :=
  placesAt r α c (t + 1) = placesAt r α c t ∧ aimsAt r α c t i = placesAt r α c t i ∧
  (∀ j, j ≠ i → aimsAt r α c (t + 1) j = aimsAt r α c t j) ∧
  ∃ Q σ s, Sight (lower (placesAt r α c t i).2 (placesAt r α c t)) w.1.col i Q ∧
    GridStep σ w.1.n (palette w.1.col) Q (placesAt r α c t i).1 s ∧
    Toward (δ / α) (placesAt r α c t i) (aimsAt r α c (t + 1) i) s

/-- **One event in any frame, in folded units.** -/
theorem unit_event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) :
    (∃ e, Cells (placesAt r α c t) e ∧ Cells (placesAt r α c (t + 1)) e) ∧
    ((placesAt r α c (t + 1) = placesAt r α c t ∧ aimsAt r α c (t + 1) = aimsAt r α c t) ∨
      (∃ i β, 0 ≤ β ∧ β ≤ 1 ∧
        placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β ∧
        (∀ j, j ≠ i → placesAt r α c (t + 1) j = placesAt r α c t j) ∧ aimsAt r α c (t + 1) = aimsAt r α c t) ∨
      ∃ i, Looking r α c t i) ∧
    ∀ i, r.Looks t i → Looking r α c t i := by
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have look : ∀ i, (∃ z, LookAt r t i z) → Looking r α c t i := by
    rintro i ⟨z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hd, hD⟩
    obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hD
    have hz' : aimAt r (t + 1) i = z := by rw [hg, Function.update_self]
    refine ⟨?_, ?_, fun j hj => ?_, Q, σ, s, hQ, hs, β, b0, b1, ?_, hd.imp id fun hd => ?_⟩
    · unfold placesAt; rw [hp]
    · unfold placesAt aimsAt shape; rw [hi]
    · unfold aimsAt shape; rw [hg, Function.update_of_ne hj]
    · have h1 : spot w.1.n α c 0 z = partWay (spot w.1.n α c 0 (r.posAt t i)) (spot w.1.n α c 0 D) β :=
        shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz
      have h3 : spot w.1.n α c 0 D = (s.1, s.2 + (placesAt r α c t i).2) := by
        rw [← eD]
        refine Prod.ext rfl ?_
        show (D 1 - 0) / α = (D 1 - r.posAt t i 1) / α + (r.posAt t i 1 - 0) / α
        ring
      rw [h3] at h1
      show shape w.1.n α c (aimAt r (t + 1)) i = _
      unfold shape
      rw [hz']
      exact h1
    · have cz : FCol w.1.n (e i) (fold w.1.n ((z 0 - c) / α)) := by
        rw [hz 0]; exact plane_between hn hα (he i).1 hcD (on_way b0 b1)
      have := sqDist_spot (h := 0) hn (e i).isLt hδ.le (he i).1 cz hd
      show _ ≤ sqDist _ (shape w.1.n α c (aimAt r (t + 1)) i)
      unfold shape; rw [hz']; exact this
  have hev := run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))
  refine ⟨?_, ?_, fun i hi => look i (hev.2 i hi)⟩
  · refine ⟨e, fun j => (he j).1, fun j => ?_⟩
    show FCol w.1.n (e j) (fold w.1.n ((r.posAt (t + 1) j 0 - c) / α))
    rcases hev.1 with ⟨hp, -⟩ | ⟨i, q, hq, hp, -⟩ | ⟨i, z, σ, D, β, O, -, hp, -⟩
    · rw [hp]; exact (he j).1
    · rw [hp]
      by_cases hj : j = i
      · subst hj
        obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
        rw [Function.update_self, eq 0]
        exact plane_between hn hα (he j).1 (he j).2 (on_way b0 b1)
      · rw [Function.update_of_ne hj]; exact (he j).1
    · rw [hp]; exact (he j).1
  · rcases hev.1 with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, hl⟩
    · exact .inl ⟨by unfold placesAt; rw [hp], by unfold aimsAt; rw [hg]⟩
    · obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
      refine .inr (.inl ⟨i, β, b0, b1, ?_, fun j hj => ?_, by unfold aimsAt; rw [hg]⟩)
      · unfold placesAt aimsAt shape
        rw [hp, Function.update_self]
        exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
      · unfold placesAt shape; rw [hp, Function.update_of_ne hj]
    · exact .inr (.inr ⟨i, look i hl⟩)

theorem completes_aims {t : ℕ} {i : Fin w.1.n} (hi : r.Completes t i) :
    placesAt r α c (t + 1) i = aimsAt r α c t i := by
  obtain ⟨y, hy, h⟩ := pos_of_completes_moving (r := r) hi
  have e : aimAt r t i = y := by
    show Two.aimBy program (r.state t) i = y
    unfold Two.aimBy; rw [hy]
  unfold placesAt aimsAt shape
  rw [e, ← h]

/-- What one event does to one robot. -/
theorem robot_event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) (i : Fin w.1.n) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β ∧
      aimsAt r α c (t + 1) i = aimsAt r α c t i) ∨ Looking r α c t i := by
  have same : placesAt r α c (t + 1) i = placesAt r α c t i → aimsAt r α c (t + 1) i = aimsAt r α c t i →
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β ∧
        aimsAt r α c (t + 1) i = aimsAt r α c t i := fun h1 h3 =>
    ⟨0, le_rfl, zero_le_one, by rw [h1]; unfold partWay; simp, h3⟩
  rcases (unit_event hδ hr hn h2 hFr).2.1 with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, hl⟩
  · exact .inl (same (by rw [h1]) (by rw [h3]))
  · by_cases hi : i = j
    · subst hi; exact .inl ⟨β, b0, b1, hj, by rw [h3]⟩
    · exact .inl (same (hne i hi) (by rw [h3]))
  · by_cases hi : i = j
    · subst hi; exact .inr hl
    · exact .inl (same (by rw [hl.1]) (hl.2.2.1 i hi))

/-- **Every event keeps a firm break** as long as its places are no homecoming. -/
theorem firm_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {μ : ℝ}
    (hF : Firm (placesAt r α c t) (aimsAt r α c t) μ) (hno : ¬ ∃ H, HomeX (placesAt r α c t) H) :
    Firm (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) μ := by
  obtain ⟨⟨e, hc, hc'⟩, hev, -⟩ := unit_event hδ hr hn h2 hFr
  rcases hev with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, h1, -, hne, Q, σ, s, hQ, hs, hT⟩
  · rw [h1, h3]; exact hF
  · rw [h3]; exact firm_move hn hc hc' hF b0 b1 hj hne
  · rw [h1]; exact firm_look (div_pos hδ hFr.1).le hn hc hF hno hQ hs hT hne

/-- **Every event keeps a homecoming** as long as a leader is not at home. -/
theorem coming_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {H : ℝ}
    (hF : Coming (placesAt r α c t) (aimsAt r α c t) H) (hH : HomeX (placesAt r α c t) H) :
    Coming (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) H := by
  obtain ⟨⟨e, hc, hc'⟩, hev, -⟩ := unit_event hδ hr hn h2 hFr
  rcases hev with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, h1, -, hne, Q, σ, s, hQ, hs, hT⟩
  · rw [h1, h3]; exact hF
  · rw [h3]; exact coming_move hn hc hc' hF b0 b1 hj hne
  · rw [h1]; exact coming_look (div_pos hδ hFr.1).le hn hc hF hH hQ hs hT hne

/-! ## All leaders at home -/

/-- An equidistant level row in which nobody moves is a row in the sense of `RowPhase`. -/
theorem onRow_of {n : ℕ} (hn : 5 ≤ n) {p : Fin n → P} (he : Equi n α c (Finset.univ.image p))
    (hl : ∀ i j, p i 1 = p j 1) : ∃ L R k, Two.OnRow p p L R k := by
  obtain ⟨hα, he⟩ := he
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hf : ∀ i : Fin n, ∃ j, p j 0 = c + α * (((i : ℕ) : ℝ) - half n) := fun i => by
    obtain ⟨q, hq, h⟩ := he i i.isLt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rw [div_eq_iff hα.ne'] at h
    exact ⟨j, by linarith⟩
  choose f hf using hf
  have hinj : Function.Injective f := fun a b hab => by
    have h1 := hf a
    rw [hab, hf b] at h1
    have h1 : α * (((a : ℕ) : ℝ) - half n) = α * (((b : ℕ) : ℝ) - half n) := by linarith
    have h1 := mul_left_cancel₀ hα.ne' h1
    have : ((a : ℕ) : ℝ) = (b : ℕ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hg : ∀ j, p j 0 = c + α * (((g.symm j : ℕ) : ℝ) - half n) := fun j => by
    have := hf (g.symm j)
    rwa [show f (g.symm j) = j from g.apply_symm_apply j] at this
  have ord : ∀ i j, g.symm i < g.symm j → p i 0 < p j 0 := fun i j hij => by
    rw [hg i, hg j]
    have : ((g.symm i : ℕ) : ℝ) < (g.symm j : ℕ) := by exact_mod_cast hij
    nlinarith
  have hpl : ∀ j, Two.place n (c - α * half n) (c + α * half n) (g.symm j) = p j 0 := fun j => by
    rw [hg j, hh]
    unfold Two.place
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨c - α * half n, c + α * half n, g.symm, ?_, hl, fun _ => rfl, fun i j hij => ?_, fun i => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · have : 0 < half n := by rw [hh]; linarith
    nlinarith [mul_pos hα this]
  · have := ord i j hij; exact ⟨this, this, this, this⟩
  · rw [hpl i]; exact .inl ⟨le_rfl, le_rfl⟩
  · rw [hg i, hi]; push_cast; ring
  · rw [hg i, hi, Nat.cast_sub (by omega), hh]; push_cast; ring

/-- **When all leaders are at home the state is clean.** -/
theorem coming_clean (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {H : ℝ} (hF : Coming (placesAt r α c t) (aimsAt r α c t) H)
    (hb : ∀ b l, Leads (placesAt r α c t) b l → (placesAt r α c t l).1 = b) :
    Clean α c (r.posAt t) (aimAt r t) w.1.col := by
  obtain ⟨hα, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  have hcy : Cells (aimsAt r α c t) e := fun j => (he j).2
  have hx : ∀ j, (placesAt r α c t j).2 = H ∧ aimsAt r α c t j = placesAt r α c t j ∧
      (placesAt r α c t j).1 = ((e j : ℕ) : ℝ) - half w.1.n := fun j => by
    rcases inner_or hn hc j with hf | ⟨b, hl⟩
    · obtain ⟨a, a'⟩ := hF.foll j hf
      have h1 := inner_at hn hc hf
      have h3 := inner_at hn hcy (same_inner hn hc hcy hf)
      exact ⟨a, Prod.ext (h3.trans h1.symm) (a'.trans a.symm), h1⟩
    · obtain ⟨⟨a, a1, a2⟩, ⟨a3, a4⟩, -⟩ := hF.lead b j hl
      have h1 := hb b j hl
      rw [h1, offs_self] at a1 a3
      have a0 : offs b (aimsAt r α c t j).1 = 0 := le_antisymm a1 a
      rw [a0] at a4
      exact ⟨by linarith, Prod.ext ((offs_zero a0).trans h1.symm) (a4.trans a3.symm),
        h1.trans ((lead_iff hn hc).1 hl).2⟩
  have hgp : aimAt r t = r.posAt t := by
    funext i
    have h1 : shape w.1.n α c (aimAt r t) i = shape w.1.n α c (r.posAt t) i := (hx i).2.1
    have a : fold w.1.n ((aimAt r t i 0 - c) / α) = fold w.1.n ((r.posAt t i 0 - c) / α) := congrArg Prod.fst h1
    have b : (aimAt r t i 1 - 0) / α = (r.posAt t i 1 - 0) / α := congrArg Prod.snd h1
    have := fold_sub hn (e i).isLt (he i).1 (he i).2
    have x1 : (aimAt r t i 0 - c) / α = (r.posAt t i 0 - c) / α := by linarith
    have x1 := (div_left_inj' hα.ne').1 x1
    have x2 := (div_left_inj' hα.ne').1 b
    ext k
    fin_cases k
    · show aimAt r t i 0 = r.posAt t i 0; linarith
    · show aimAt r t i 1 = r.posAt t i 1; linarith
  have hE : Equi w.1.n α c (Finset.univ.image (r.posAt t)) :=
    equi_of_cells hα hn (fun i => (he i).1) fun i => (hx i).2.2
  obtain ⟨L, R, k, hR⟩ := onRow_of hn hE fun i j => by
    have h1 : (r.posAt t i 1 - 0) / α = H := (hx i).1
    have h3 : (r.posAt t j 1 - 0) / α = H := (hx j).1
    have := (div_left_inj' hα.ne').1 (h1.trans h3.symm)
    linarith
  rw [hgp]
  exact Six.Service.clean_row hn h2 w.2.2.2 hR hE

/-! ## Heights that fall in every epoch -/

/-- `X` follows the place and `Y` the target of robot `i`; no event raises the target value, and the place value stays under
both. -/
def Sinks (X Y : ℕ → ℝ) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t < T → Y (t + 1) ≤ Y t ∧ X (t + 1) ≤ max (X t) (Y t)

/-- Every *Look* of robot `i` gives a target value `0` or lower by `d`, and it arrives at its target. -/
def Falls (r : SepERun (axesAt δ) program w.1 w.junk) (i : Fin w.1.n) (d : ℝ) (X Y : ℕ → ℝ) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t < T → (r.Looks t i → Y (t + 1) ≤ max 0 (X t - d)) ∧ (r.Completes t i → X (t + 1) = Y t)

theorem Sinks.mono {X Y : ℕ → ℝ} {s T : ℕ} (h : Sinks X Y s T) :
    ∀ {a b}, s ≤ a → a ≤ b → b ≤ T → Y b ≤ Y a ∧ max (X b) (Y b) ≤ max (X a) (Y a) := by
  intro a b ha hab
  induction b, hab using Nat.le_induction with
  | base => exact fun _ => ⟨le_rfl, le_rfl⟩
  | succ b hb ih =>
    intro hT
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨j1, j2⟩ := h b (by omega) (by omega)
    exact ⟨j1.trans i1, (max_le j2 (j1.trans (le_max_right _ _))).trans i2⟩

theorem epoch_falls {i : Fin w.1.n} {d : ℝ} {X Y : ℕ → ℝ} {s u : ℕ} (he : r.Epoch s u) (h1 : Sinks X Y s u)
    (h3 : Falls r i d X Y s u) : max (X u) (Y u) ≤ max 0 (max (X s) (Y s) - d) := by
  obtain ⟨a, b, sa, ab, bu, hl, hc⟩ := he.2 i
  have hab : a ≠ b := by
    rintro rfl
    have := hl.1.symm.trans hc.1
    cases this
  have k1 := (h3 a sa (by omega)).1 hl
  have k2 : X a ≤ max (X s) (Y s) := (le_max_left _ _).trans (h1.mono le_rfl sa (by omega)).2
  have k3 : Y (a + 1) ≤ max 0 (max (X s) (Y s) - d) := k1.trans (max_le_max le_rfl (by linarith))
  have k4 := (h1.mono (a := a + 1) (b := b) (by omega) (by omega) bu.le).1.trans k3
  have k5 := (h3 b (by omega) bu).2 hc
  have k6 := (h1 b (by omega) bu).1.trans k4
  exact (h1.mono (a := b + 1) (b := u) (by omega) (by omega) le_rfl).2.trans (max_le (k5 ▸ k4) k6)

theorem epochs_falls {i : Fin w.1.n} {d : ℝ} (hd : 0 ≤ d) {X Y : ℕ → ℝ} {T : ℕ} : ∀ (N : ℕ) {s : ℕ},
    r.EpochsBetween N s T → Sinks X Y s T → Falls r i d X Y s T →
      max (X T) (Y T) ≤ max 0 (max (X s) (Y s) - N * d)
  | 0, s, h, h1, _ => by
    refine (h1.mono le_rfl (epochs_le h) le_rfl).2.trans (le_max_of_le_right ?_)
    push_cast; linarith
  | N + 1, s, ⟨u, hu, h⟩, h1, h3 => by
    have hT := epochs_le h
    have a := epoch_falls hu (fun t ht ht' => h1 t ht (by omega)) (fun t ht ht' => h3 t ht (by omega)) (i := i) (d := d)
    have b := epochs_falls hd N h (fun t ht ht' => h1 t (hu.1.trans ht) ht') (fun t ht ht' => h3 t (hu.1.trans ht) ht')
    refine b.trans ?_
    have hN : (0 : ℝ) ≤ N * d := mul_nonneg (Nat.cast_nonneg N) hd
    refine max_le (le_max_left _ _) ?_
    rcases le_total (max (X s) (Y s) - d) 0 with h0 | h0
    · rw [max_eq_left h0] at a
      exact le_max_of_le_left (by linarith)
    · rw [max_eq_right h0] at a
      refine le_max_of_le_right ?_
      push_cast; linarith

theorem part_le_max {a b β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : a + β * (b - a) ≤ max a b := by
  rcases on_way (a := a) (b := b) h0 h1 with h | h
  · exact le_max_of_le_right h.2
  · exact le_max_of_le_left h.2

/-! ## The settled break ends -/

/-- **From a firm settled break to a homecoming**, in `2 N` epochs if all heights above the lowest leader are at most `N`
least moves. -/
theorem firm_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {μ : ℝ}
    (hF : Firm (placesAt r α c s) (aimsAt r α c s) μ)
    (hN : ∀ i, (placesAt r α c s i).2 - (μ - 1 / 10) ≤ N * (δ / α) ∧
      (aimsAt r α c s i).2 - (μ - 1 / 10) ≤ N * (δ / α)) (hT : r.EpochsBetween (N + N) s T) :
    ∃ t H, s ≤ t ∧ t ≤ T ∧ Coming (placesAt r α c t) (aimsAt r α c t) H ∧ HomeX (placesAt r α c t) H := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  by_contra hno
  push Not at hno
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  have key : ∀ t, s ≤ t → t ≤ T → Firm (placesAt r α c t) (aimsAt r α c t) μ ∧ ¬ ∃ H, HomeX (placesAt r α c t) H := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun h => ⟨hF, fun ⟨H, hH⟩ => hno s H le_rfl h (hF.coming hH) hH⟩
    | succ t ht ih =>
      intro h
      obtain ⟨a, a'⟩ := ih (by omega)
      have b := firm_step hδ hr hn h2 (fr t ht) a a'
      exact ⟨b, fun ⟨H, hH⟩ => hno (t + 1) H (by omega) h (b.coming hH) hH⟩
  obtain ⟨e, -⟩ := (unit_event hδ hr hn h2 hFr).1
  -- the cells stay, so leaders stay leaders
  have cells : ∃ e, ∀ t ≥ s, Cells (placesAt r α c t) e := by
    obtain ⟨hα, e, he⟩ := id hFr
    refine ⟨e, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact fun j => (he j).1
    | succ t ht ih =>
      obtain ⟨e', h1, h3⟩ := (unit_event hδ hr hn h2 (fr t ht)).1
      have : e' = e := Equiv.ext fun j => Fin.ext ((h1 j).index hn (ih j))
      exact this ▸ h3
  obtain ⟨e, hc⟩ := cells
  obtain ⟨U, hU, hU'⟩ := epochs_add N hT
  have sU := epochs_le hU
  have UT := epochs_le hU'
  -- no robot rises, and who looks for a lower height falls
  have sinks : ∀ i (k : ℝ), Sinks (fun t => (placesAt r α c t i).2 - k) (fun t => (aimsAt r α c t i).2 - k) s T := by
    intro i k t ht htT
    rcases robot_event hδ hr hn h2 (fr t ht) i with ⟨β, b0, b1, h1, h3⟩ | ⟨h1, h3, -, Q, σ, z, hQ, hs, hTo⟩
    · refine ⟨(congrArg (fun a : ℝ × ℝ => a.2 - k) h3).le, ?_⟩
      show (placesAt r α c (t + 1) i).2 - k ≤ max ((placesAt r α c t i).2 - k) ((aimsAt r α c t i).2 - k)
      rw [h1, part_snd, max_sub_sub_right]
      linarith [part_le_max (a := (placesAt r α c t i).2) (b := (aimsAt r α c t i).2) b0 b1]
    · obtain ⟨a, a'⟩ := key t ht htT.le
      obtain ⟨d1, d2⟩ := firm_dest hn (hc t ht) a a' hQ hs
      refine ⟨?_, le_max_of_le_left (congrArg (fun a : Fin w.1.n → ℝ × ℝ => (a i).2 - k) h1).le⟩
      have : (aimsAt r α c (t + 1) i).2 ≤ (placesAt r α c t i).2 := by
        rcases inner_or hn (hc t ht) i with hf | ⟨b, hl⟩
        · rcases d2 hf with ⟨rfl, -⟩ | rfl
          · exact (Toward.vert (k := (placesAt r α c t i).2) hq.le (by rwa [sub_self]) le_rfl).2.2.1
          · exact (hTo.vert hq.le (a.foll i hf).1.1).2.2.1
        · obtain ⟨-, -, c2, c3⟩ := a.lead b i hl
          rw [d1 b hl] at hTo
          exact (hTo.vert hq.le (c2.trans c3)).2.2.1
      show (aimsAt r α c (t + 1) i).2 - k ≤ (aimsAt r α c t i).2 - k
      rw [h3]; linarith
  -- the leaders come to one height
  have leads : ∀ t, U ≤ t → t ≤ T → ∀ b l, Leads (placesAt r α c t) b l → (placesAt r α c t l).2 = μ := by
    intro t ht htT b l hl
    have hl₀ : ∀ t' ≥ s, Leads (placesAt r α c t') b l := fun t' h' =>
      same_lead hn (hc t (sU.trans ht)) (hc t' h') hl
    have f := epochs_falls (i := l) (d := δ / α) hq.le (X := fun t => (placesAt r α c t l).2 - μ)
      (Y := fun t => (aimsAt r α c t l).2 - μ) N hU (fun t h1 h3 => sinks l μ t h1 (by omega)) (fun t h1 h3 => by
      refine ⟨fun hk => ?_, fun hk => congrArg (fun a : ℝ × ℝ => a.2 - μ) (completes_aims hk)⟩
      obtain ⟨-, -, -, Q, σ, z, hQ, hs, hTo⟩ := (unit_event hδ hr hn h2 (fr t h1)).2.2 l hk
      obtain ⟨a, a'⟩ := key t h1 (by omega)
      have d1 := (firm_dest hn (hc t h1) a a' hQ hs).1 b (hl₀ t h1)
      obtain ⟨-, -, c2, c3⟩ := a.lead b l (hl₀ t h1)
      rw [d1] at hTo
      exact (hTo.vert hq.le (c2.trans c3)).2.2.2)
    have g := ((sinks l μ).mono sU ht htT).2.trans f
    have b1 : max ((placesAt r α c s l).2 - μ) ((aimsAt r α c s l).2 - μ) - N * (δ / α) ≤ 0 := by
      rw [sub_nonpos]
      exact max_le (by linarith [(hN l).1]) (by linarith [(hN l).2])
    rw [max_eq_left b1] at g
    have g1 := (le_max_left _ _).trans g
    obtain ⟨-, -, c2, c3⟩ := (key t (sU.trans ht) htT).1.lead b l hl
    linarith
  -- the followers come to the height below them
  have folls : ∀ f, Inner w.1.n (placesAt r α c T f).1 → (placesAt r α c T f).2 = μ - 1 / 10 := by
    intro f hf
    have hf₀ : ∀ t' ≥ s, Inner w.1.n (placesAt r α c t' f).1 := fun t' h' =>
      same_inner hn (hc T (sU.trans UT)) (hc t' h') hf
    have g := epochs_falls (i := f) (d := δ / α) hq.le (X := fun t => (placesAt r α c t f).2 - (μ - 1 / 10))
      (Y := fun t => (aimsAt r α c t f).2 - (μ - 1 / 10)) N hU'
      (fun t h1 h3 => sinks f (μ - 1 / 10) t (sU.trans h1) h3) (fun t h1 h3 => by
      refine ⟨fun hk => ?_, fun hk => congrArg (fun a : ℝ × ℝ => a.2 - (μ - 1 / 10)) (completes_aims hk)⟩
      have h1' := sU.trans h1
      obtain ⟨-, -, -, Q, σ, z, hQ, hs, hTo⟩ := (unit_event hδ hr hn h2 (fr t h1')).2.2 f hk
      obtain ⟨a, a'⟩ := key t h1' h3.le
      rcases (firm_dest hn (hc t h1') a a' hQ hs).2 (hf₀ t h1') with ⟨-, h⟩ | rfl
      · exact absurd (leads t h1 h3.le) h
      · exact (hTo.vert hq.le (a.foll f (hf₀ t h1')).1.1).2.2.2)
    have m := ((sinks f (μ - 1 / 10)).mono le_rfl sU UT).2
    have b1 : max ((placesAt r α c U f).2 - (μ - 1 / 10)) ((aimsAt r α c U f).2 - (μ - 1 / 10)) - N * (δ / α) ≤ 0 := by
      rw [sub_nonpos]
      exact m.trans (max_le (hN f).1 (hN f).2)
    rw [max_eq_left b1] at g
    have g1 := (le_max_left _ _).trans g
    linarith [((key T (sU.trans UT) le_rfl).1.foll f hf).1.1]
  obtain ⟨a, a'⟩ := key T (sU.trans UT) le_rfl
  obtain ⟨b₀, l₀, hl₀, -⟩ := a.low
  refine a' ⟨μ - 1 / 10, folls, fun b l hl => ?_, b₀, l₀, hl₀, fun h => ?_⟩
  · rw [(a.lead b l hl).1, leads T UT le_rfl b l hl]
    norm_num
  · have := (a.lead b₀ l₀ hl₀).1
    rw [h, offs_self] at this
    norm_num at this

/-! ## The homecoming ends -/

/-- **From a homecoming to a clean state**, in `N` epochs if a grid unit is at most `N` least moves. -/
theorem coming_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {H : ℝ}
    (hF : Coming (placesAt r α c s) (aimsAt r α c s) H) (hN : 1 ≤ N * (δ / α)) (hT : r.EpochsBetween N s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Clean α c (r.posAt t) (aimAt r t) w.1.col := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  have sT := epochs_le hT
  by_contra hno
  push Not at hno
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  have home : ∀ t, s ≤ t → t ≤ T → Coming (placesAt r α c t) (aimsAt r α c t) H → HomeX (placesAt r α c t) H := by
    intro t ht htT a
    refine ⟨fun f hf => (a.foll f hf).1, fun b l hl => ?_, ?_⟩
    · obtain ⟨⟨a1, a2, a3⟩, ⟨a4, -⟩, -⟩ := a.lead b l hl
      exact ⟨⟨a1.trans a2, a3⟩, a4⟩
    · by_contra hb
      push Not at hb
      exact hno t ht htT (coming_clean hn h2 (fr t ht) a hb)
  have key : ∀ t, s ≤ t → t ≤ T → Coming (placesAt r α c t) (aimsAt r α c t) H := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hF
    | succ t ht ih =>
      intro h
      have a := ih (by omega)
      exact coming_step hδ hr hn h2 (fr t ht) a (home t ht (by omega) a)
  have cells : ∃ e, ∀ t ≥ s, Cells (placesAt r α c t) e := by
    obtain ⟨hα, e, he⟩ := id hFr
    refine ⟨e, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact fun j => (he j).1
    | succ t ht ih =>
      obtain ⟨e', h1, h3⟩ := (unit_event hδ hr hn h2 (fr t ht)).1
      have : e' = e := Equiv.ext fun j => Fin.ext ((h1 j).index hn (ih j))
      exact this ▸ h3
  obtain ⟨e, hc⟩ := cells
  refine hno T sT le_rfl (coming_clean hn h2 (fr T sT) (key T sT le_rfl) fun b l hl => ?_)
  have hl₀ : ∀ t' ≥ s, Leads (placesAt r α c t') b l := fun t' h' => same_lead hn (hc T sT) (hc t' h') hl
  have dest : ∀ t, s ≤ t → t < T → Looking r α c t l →
      offs b (aimsAt r α c (t + 1) l).1 ≤ offs b (placesAt r α c t l).1 ∧
      offs b (aimsAt r α c (t + 1) l).1 ≤ max 0 (offs b (placesAt r α c t l).1 - δ / α / 2) := by
    rintro t h1 h3 ⟨-, -, -, Q, σ, z, hQ, hs, hTo⟩
    have a := key t h1 h3.le
    have d1 := (coming_dest hn (hc t h1) (home t h1 h3.le a) hQ hs).1 b (hl₀ t h1)
    obtain ⟨⟨a1, a2, a3⟩, ⟨a4, -⟩, -⟩ := a.lead b l (hl₀ t h1)
    rw [d1] at hTo
    obtain ⟨⟨-, c1⟩, -, -, c2⟩ := hTo.home hq.le (a1.trans a2) a4
    exact ⟨c1, c2⟩
  have g := epochs_falls (i := l) (d := δ / α / 2) (by linarith) (X := fun t => offs b (placesAt r α c t l).1)
    (Y := fun t => offs b (aimsAt r α c t l).1) N hT (fun t h1 h3 => by
      rcases robot_event hδ hr hn h2 (fr t h1) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨(congrArg (fun a : ℝ × ℝ => offs b a.1) k3).le, ?_⟩
        obtain ⟨-, -, a5⟩ := (key t h1 h3.le).lead b l (hl₀ t h1)
        show offs b (placesAt r α c (t + 1) l).1 ≤ _
        rw [k1, part_fst, offs_mix a5 b0 b1]
        exact part_le_max b0 b1
      · refine ⟨?_, le_max_of_le_left (congrArg (fun a : Fin w.1.n → ℝ × ℝ => offs b (a l).1) hk.1).le⟩
        show offs b (aimsAt r α c (t + 1) l).1 ≤ offs b (aimsAt r α c t l).1
        rw [hk.2.1]; exact (dest t h1 h3 hk).1)
    (fun t h1 h3 => ⟨fun hk => (dest t h1 h3 ((unit_event hδ hr hn h2 (fr t h1)).2.2 l hk)).2,
      fun hk => congrArg (fun a : ℝ × ℝ => offs b a.1) (completes_aims hk)⟩)
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := hF.lead b l (hl₀ s le_rfl)
  have b1 : max (offs b (placesAt r α c s l).1) (offs b (aimsAt r α c s l).1) - N * (δ / α / 2) ≤ 0 := by
    rw [max_eq_left a2]; linarith
  rw [max_eq_left b1] at g
  obtain ⟨⟨c1, c2, -⟩, -⟩ := (key T sT le_rfl).lead b l hl
  exact offs_zero (le_antisymm ((le_max_left _ _).trans g) (c1.trans c2))

/-! ## The bound by the spread, and the assembly -/

/-- The spread `E` of `OverClean`, in grid units. -/
theorem spread_units (hδ : 0 < δ) (hα : 0 < α) {s E : ℕ}
    (hE : ∀ i j, (|aimAt r s i 1 - aimAt r s j 1| + |r.posAt s i 1 - r.posAt s j 1| + α) / δ ≤ E) :
    (∀ i j, (placesAt r α c s i).2 - (placesAt r α c s j).2 + 1 ≤ E * (δ / α) ∧
      (aimsAt r α c s i).2 - (aimsAt r α c s j).2 + 1 ≤ E * (δ / α)) := by
  intro i j
  have h1 := (div_le_iff₀ hδ).1 (hE i j)
  have a := le_abs_self (aimAt r s i 1 - aimAt r s j 1)
  have a' := abs_nonneg (aimAt r s i 1 - aimAt r s j 1)
  have b := le_abs_self (r.posAt s i 1 - r.posAt s j 1)
  have b' := abs_nonneg (r.posAt s i 1 - r.posAt s j 1)
  have e1 : (E : ℝ) * (δ / α) = E * δ / α := by ring
  rw [e1]
  constructor
  · show (r.posAt s i 1 - 0) / α - (r.posAt s j 1 - 0) / α + 1 ≤ _
    rw [show (r.posAt s i 1 - 0) / α - (r.posAt s j 1 - 0) / α + 1 = (r.posAt s i 1 - r.posAt s j 1 + α) / α by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hα.le
  · show (aimAt r s i 1 - 0) / α - (aimAt r s j 1 - 0) / α + 1 ≤ _
    rw [show (aimAt r s i 1 - 0) / α - (aimAt r s j 1 - 0) / α + 1 = (aimAt r s i 1 - aimAt r s j 1 + α) / α by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hα.le

/-- **From a firm settled break to a clean state** in `3 E` epochs. -/
theorem firm_clean (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T E : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {μ : ℝ}
    (hF : Firm (placesAt r α c s) (aimsAt r α c s) μ)
    (hE : ∀ i j, (|aimAt r s i 1 - aimAt r s j 1| + |r.posAt s i 1 - r.posAt s j 1| + α) / δ ≤ E)
    (hT : r.EpochsBetween (E + E + E) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Clean α c (r.posAt t) (aimAt r t) w.1.col := by
  have sp := spread_units (c := c) hδ hFr.1 hE
  obtain ⟨b, l, hl, e₀⟩ := hF.low
  obtain ⟨-, -, c2, c3⟩ := hF.lead b l hl
  obtain ⟨U, hU, hU'⟩ := epochs_add (E + E) hT
  obtain ⟨t, H, st, tU, hC, -⟩ := firm_ends hδ hr hn h2 (N := E) hFr hF (fun i => by
    obtain ⟨a, a'⟩ := sp i l
    constructor <;> linarith) hU
  obtain ⟨u, tu, uT, h⟩ := coming_ends hδ hr hn h2 (N := E) (p2_frame δ hδ w r hr hn h2 α c s hFr t st) hC
    (by have := (sp l l).1; linarith) (epochs_earlier tU hU')
  exact ⟨u, st.trans tu, uT, h⟩

/-- **A homecoming for even `n`** ends in a clean state in `E` epochs, with no further hypothesis. -/
theorem homing_clean_even (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T E : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hF : Homing (shape w.1.n α c (r.posAt s)) (shape w.1.n α c (aimAt r s)))
    (hE : ∀ i j, (|aimAt r s i 1 - aimAt r s j 1| + |r.posAt s i 1 - r.posAt s j 1| + α) / δ ≤ E)
    (hT : r.EpochsBetween E s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Clean α c (r.posAt t) (aimAt r t) w.1.col := by
  have sp := spread_units (c := c) hδ hFr.1 hE
  obtain ⟨H, hC⟩ := coming_of_homing hF fun l hl => by
    exfalso
    have h0 : 0 < half w.1.n := by
      have : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
      show 0 < ((w.1.n : ℝ) - 1) / 2; linarith
    rcases (base_even ho).1 hl.1 with h | h <;> linarith
  exact coming_ends hδ hr hn h2 hFr hC (by have := (sp ⟨0, by omega⟩ ⟨0, by omega⟩).1; linarith) hT

end runs

/-- **What is left of `OverClean`**, STATED ONLY, not searched: in a run every settled break is firm (no old target below the
lowest leader, none above for a follower on its last height), and for odd `n` no pending move of a homecoming crosses the
middle base.  It speaks about states that a run reaches; for planted old targets it looks false by hand (not in Lean). -/
def OverFirm : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c t,
  Framed α c (r.posAt t) (aimAt r t) →
  (Settled (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) →
    ∃ μ, Firm (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) μ) ∧
  (Homing (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) →
    ∀ l, Leads (shape w.1.n α c (r.posAt t)) 0 l →
      0 ≤ (shape w.1.n α c (r.posAt t) l).1 * (shape w.1.n α c (aimAt r t) l).1)

/-- **S7, from the end of the start to a clean state**, with `C = 3`.  CONDITIONAL on `OverFirm`. -/
theorem overClean_of (hO : OverFirm) : OverClean := by
  refine ⟨3, fun δ hδ w hn h2 r hr α c s hFr hOv E hE T hT => ?_⟩
  rcases hOv with h | h | h
  · exact ⟨s, le_rfl, epochs_le hT, h⟩
  · obtain ⟨μ, hF⟩ := (hO δ hδ w hn h2 r hr α c s hFr).1 h
    exact firm_clean hδ hr hn h2 hFr hF hE (epochs_fewer hT (by omega))
  · obtain ⟨H, hC⟩ := coming_of_homing h ((hO δ hδ w hn h2 r hr α c s hFr).2 h)
    have sp := spread_units (c := c) hδ hFr.1 hE
    exact coming_ends hδ hr hn h2 (N := E) hFr hC
      (by have := (sp ⟨0, by omega⟩ ⟨0, by omega⟩).1; linarith) (epochs_fewer hT (by omega))

end SevenOver

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
