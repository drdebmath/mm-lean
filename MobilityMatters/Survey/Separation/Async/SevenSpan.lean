module

public import MobilityMatters.Survey.Separation.Async.SevenService

@[expose] public section

/-!
# Seventh revision for `separation/async`: `Span`, reduced to the time before the first complete break

Hub task 7161.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`Span` is neither proved nor refuted here.**  It is reduced to two narrower statements about the time before the first
complete break; everything after that break is proved.

| source | Lean | status |
|---|---|---|
| ours, S2, on pp. 187-189: no drift before the first clean state | `Span` by `SevenSpan.span_of` | PROVED (CONDITIONAL: `SevenSpan.FirstTargets`, `SevenSpan.TrueBreaks`); `FirstTargets` and `Span` are false, so it gives nothing |
| ours, open part 1: before the first complete break the targets of the *followers* stay within `κ + 4/5` below and `1/2` above the start | `SevenSpan.FirstTargets` | REFUTED: `not_firstTargets` (`Async/SevenLowLooks.lean`, task 7190) |
| ours, open part 2: the first complete break is not transient | `SevenSpan.TrueBreaks` | PROVED for all `n`: `trueBreaks` (`Async/SevenEvenClimb.lean`, task 7189) |
| ours: the leaders wait, or they come home, over a floor `V` | `SevenSpan.Rest`, `SevenSpan.Back`, `SevenSpan.Calm` | DEFINED |
| a calm state stays calm until the first clean state, over the same floor | `SevenSpan.calm_succ` | PROVED, no hypothesis on the run |
| **no drift after a calm state**: until the first clean state all heights stay between the floor and the greatest height | `SevenSpan.calm_span` | PROVED, no hypothesis on the run |
| `Span`, with better constants, for the starts at which all leaders wait | `SevenSpan.span_of_waiting_start` | PROVED, no other hypothesis |
| a finished homecoming is a clean state | `SevenSpan.clean_home` | PROVED |
| the height of a leader's target after one *Look*, every rule | `SevenSpan.look_leader` | PROVED |
| one event before the first complete break, if the followers' targets stay in their range | `SevenSpan.early_succ` | PROVED |
| `PhiDrops`, `FewReturns`, `StartLength`, `RowOver`, `OverClean` | | not used here |

`κ` is the number of colours; heights are in grid units.

## Why the two parts are enough

Before the first complete break only followers can lower the least height that a leader uses for its way down.  If their
targets are at least `lo - κ - 4/5`, a break goes to `lo - 3 κ - 28/10` at the lowest, whatever else the leaders do
(`look_leader`).  The first complete break sends the followers `1/10` lower, to `lo - 3 κ - 29/10`; from there on nothing
goes lower (`calm_span`).  `Span` allows `3 κ + 3`.  Upwards: a leader goes at most to a `Ξ`, that is `κ + 1/2` above a
follower, and the followers are at most `1/2` above the start: together `κ + 1`, exactly what `Span` allows.

## What is left (a flat list)

1. `FirstTargets`.  A signal sends a follower `κ + 1/2` below `Ξ`, a last signal `1/4` lower or higher.  To prove: a service
   that can still send a follower down has its `Ξ` not below the start, and last signals do not add up.  **By hand** the
   clause "out to `1/2` if the lowest follower is more than `3/4` below" keeps a leader that has served its outer follower
   from going down near its base, so it cannot begin a second, lower service.  This is not a proof.
2. `TrueBreaks`.  To prove: a leader comes to `2/5` only from `2 κ + 2` below all followers, or it was there at the start, or
   it stopped there on its way out to `1/2` with a follower more than `3/4` below it; in the last case the followers cannot
   rise enough.  This is not a proof either.

## Search: evidence, not a proof

Own C++ program with the literal rule, **doubles, tolerance `10⁻⁷`, not exact arithmetic**, about 24 CPU-minutes: random idle
starts that are frames, `n = 5, 6, 7` with two colours and `n = 6` with three; an archive of states in classes, scored by
how far the targets leave the range of the start; not exhaustive.

* **Control**, sixth revision: the targets go `19.5` below the start (`3 κ + 3 = 12`), from the start of task 7104 and from
  random starts.
* **Seventh revision**: at most `3 κ + 2.6` below and `1.5` above the start, no hit against `Span`.
* **The two open parts**, runs cut at the first calm state: followers' targets at most `κ + 1/2` below and `1/4` above the
  start; no complete break that was not calm.
* **By hand** the greatest depth found is `3 κ + 2.85`, so little room is left in the lower bound.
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

namespace SevenSpan

/-! ## Robots and cells -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b V : ℝ} {i l : Fin n}

theorem lead_same (hn : 5 ≤ n) (h : ∀ j, FCol n (e j) (x j).1) (h' : ∀ j, FCol n (e j) (x' j).1) (hl : Leads x b l) :
    Leads x' b l := by
  obtain ⟨hb, hw⟩ := hl
  obtain ⟨k, -, rfl, hk⟩ := fcol_of_wide hn hb hw
  have hi : (e l : ℕ) = k := (h l).index hn hk
  rcases h' l with ⟨-, w⟩ | ⟨nb, -⟩
  · exact ⟨hb, hi ▸ w⟩
  · exact absurd (hi ▸ hb) nb

theorem inner_same (hn : 5 ≤ n) (h : ∀ j, FCol n (e j) (x j).1) (h' : ∀ j, FCol n (e j) (x' j).1)
    (hf : Inner n (x l).1) : Inner n (x' l).1 := fun b hb hw => hf b hb (lead_same hn h' h ⟨hb, hw⟩).2

theorem lead_one (hn : 5 ≤ n) (h : ∀ j, FCol n (e j) (x j).1) (h1 : Leads x b i) (h2 : Leads x b l) : i = l := by
  obtain ⟨k, -, e1, hk⟩ := fcol_of_wide hn h1.1 h1.2
  obtain ⟨k', -, e2, hk'⟩ := fcol_of_wide hn h2.1 h2.2
  have a : (e i : ℕ) = k := (h i).index hn hk
  have a' : (e l : ℕ) = k' := (h l).index hn hk'
  have : (k : ℝ) = k' := by linarith
  have : k = k' := by exact_mod_cast this
  exact e.injective (Fin.ext (by omega))

/-- Every robot leads or is a follower. -/
theorem lead_or (x : Fin n → ℝ × ℝ) (j : Fin n) : Inner n (x j).1 ∨ ∃ b, Leads x b j := by
  by_cases h : Inner n (x j).1
  · exact .inl h
  · obtain ⟨b, hb, hw⟩ := base_of_not_inner h
    exact .inr ⟨b, hb, hw⟩

theorem not_lead (h : Inner n (x l).1) : ¬ Leads x b l := fun hl => h b hl.1 hl.2

/-- Every base has a follower in its half. -/
theorem own_foll (hn : 5 ≤ n) (h : ∀ j, FCol n (e j) (x j).1) (hb : Base n b) :
    ∃ f, Inner n (x f).1 ∧ Own b (x f).1 := by
  obtain ⟨k, hk, hnb, ho⟩ := own_column hn hb
  have hc := h (e.symm ⟨k, hk⟩)
  rw [Equiv.apply_symm_apply] at hc
  refine ⟨_, inner_of_fcol hn hnb hc, ?_⟩
  rcases hc with ⟨hb', -⟩ | ⟨-, e'⟩
  · exact absurd hb' hnb
  · rw [e']; exact ho

theorem inner_ex (hn : 5 ≤ n) (h : ∀ j, FCol n (e j) (x j).1) : ∃ f, Inner n (x f).1 := by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨f, hf, -⟩ := own_foll hn h hb
  exact ⟨f, hf⟩

/-! ## The distance outside the base -/

theorem offs_scale {s u : ℝ} (hs : 0 ≤ s) : offs b (b + s * (u - b)) = s * offs b u := by
  unfold offs
  split_ifs with h
  · subst h; rw [zero_add, sub_zero, abs_mul, abs_of_nonneg hs]
  · ring

theorem offs_far {u : ℝ} (h : offs b u = 2 / 5) : ¬ Near u b := by
  unfold offs at h
  unfold Near
  intro h'
  split_ifs at h with hb
  · subst hb; rw [sub_zero, h] at h'; norm_num at h'
  · rw [abs_lt] at h'
    rcases sign_cases hb with e | e <;> rw [e] at h <;> linarith [h'.1, h'.2]

/-! ## Events in folded units -/

/-- Robot `i` looks at the places `x`, and `z` is its new target: a point of its way to the destination of the rules. -/
def Look (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) : Prop :=
  ∃ (Q : GridView m) (σ β : ℝ) (s : ℝ × ℝ), Sight (lower (x i).2 x) col i Q ∧
    GridStep σ n (palette col) Q (x i).1 s ∧ 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (s.1, s.2 + (x i).2) β

/-- One event: nothing changes, one robot advances towards its target, or a robot at its target looks. -/
def Event (col : Fin n → Fin m) (x y x' y' : Fin n → ℝ × ℝ) : Prop :=
  (x' = x ∧ y' = y) ∨
  (∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ x' i = partWay (x i) (y i) β ∧ (∀ j, j ≠ i → x' j = x j) ∧ y' = y) ∨
  ∃ i, y i = x i ∧ x' = x ∧ (∀ j, j ≠ i → y' j = y j) ∧ Look col x i (y' i)

/-- The places that robot `i` sees, itself included. -/
theorem pts_iff {Q : GridView m} (hQ : Sight (lower (x i).2 x) col i Q) (p : ℝ × ℝ) :
    p ∈ pts Q (x i).1 ↔ ∃ j, p = ((x j).1, (x j).2 - (x i).2) := by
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

theorem home_iff {A : Finset (ℝ × ℝ)} {v H : ℝ} (hA : ∀ p, p ∈ A ↔ ∃ j, p = ((x j).1, (x j).2 - v)) :
    HomeAt n A H ↔ (∀ j, Inner n (x j).1 → (x j).2 - v = H) ∧
      (∀ b j, Leads x b j → (0 ≤ offs b (x j).1 ∧ offs b (x j).1 ≤ 2 / 5) ∧ (x j).2 - v = H + offs b (x j).1 / 4) ∧
      ∃ b j, Leads x b j ∧ (x j).1 ≠ b := by
  constructor
  · rintro ⟨h1, h2, p, hp, b, hb, hw, hne⟩
    refine ⟨fun j hj => h1 _ ((hA _).2 ⟨j, rfl⟩) hj, fun b j hl => h2 _ ((hA _).2 ⟨j, rfl⟩) b hl.1 hl.2, ?_⟩
    obtain ⟨j, rfl⟩ := (hA p).1 hp
    exact ⟨b, j, ⟨hb, hw⟩, hne⟩
  · rintro ⟨h1, h2, b, j, hl, hne⟩
    refine ⟨fun p hp hf => ?_, fun p hp b hb hw => ?_, _, (hA _).2 ⟨j, rfl⟩, b, hl.1, hl.2, hne⟩
    · obtain ⟨j, rfl⟩ := (hA p).1 hp; exact h1 j hf
    · obtain ⟨j, rfl⟩ := (hA p).1 hp; exact h2 b j ⟨hb, hw⟩

theorem wait_iff {A : Finset (ℝ × ℝ)} {v h : ℝ} (hA : ∀ p, p ∈ A ↔ ∃ j, p = ((x j).1, (x j).2 - v)) :
    WaitAt n A h ↔ (∀ b j, Leads x b j → offs b (x j).1 = 2 / 5 ∧ (x j).2 - v = h) ∧
      ∀ j, Inner n (x j).1 → h - 1 / 10 ≤ (x j).2 - v := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun b j hl => h1 _ ((hA _).2 ⟨j, rfl⟩) b hl.1 hl.2, fun j hj => h2 _ ((hA _).2 ⟨j, rfl⟩) hj⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp b hb hw => ?_, fun p hp hf => ?_⟩
    · obtain ⟨j, rfl⟩ := (hA p).1 hp; exact h1 b j ⟨hb, hw⟩
    · obtain ⟨j, rfl⟩ := (hA p).1 hp; exact h2 j hf

theorem image_iff (x : Fin n → ℝ × ℝ) (p : ℝ × ℝ) : p ∈ Finset.univ.image x ↔ ∃ j, p = ((x j).1, (x j).2 - 0) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩; exact ⟨j, by rw [sub_zero]⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ _, by rw [sub_zero]⟩

/-! ## The calm states -/

/-- **The leaders wait** over the floor `V`: every leader is `2/5` outside its base and at least `1/10` above `V`, its
target is on its column and not higher; one leader is exactly `1/10` above `V`; places and targets of the followers are
not below `V`, and a follower on `V` stays there. -/
structure Rest (V : ℝ) (x y : Fin n → ℝ × ℝ) : Prop where
  lead : ∀ b l, Leads x b l → offs b (x l).1 = 2 / 5 ∧ (y l).1 = (x l).1 ∧ V + 1 / 10 ≤ (y l).2 ∧ (y l).2 ≤ (x l).2
  low : ∃ b l, Leads x b l ∧ (x l).2 = V + 1 / 10
  foll : ∀ f, Inner n (x f).1 → V ≤ (x f).2 ∧ V ≤ (y f).2 ∧ ((x f).2 = V → (y f).2 = V)

/-- **The leaders come home** to the row `V`: the followers rest on it, and every leader is on its home line, with its
target between its place and its base. -/
structure Back (V : ℝ) (x y : Fin n → ℝ × ℝ) : Prop where
  foll : ∀ f, Inner n (x f).1 → (x f).2 = V ∧ (y f).2 = V
  lead : ∀ b l, Leads x b l → ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (0 ≤ offs b (x l).1 ∧ offs b (x l).1 ≤ 2 / 5) ∧
    (x l).2 = V + offs b (x l).1 / 4 ∧ (y l).1 = b + s * ((x l).1 - b) ∧ (y l).2 = V + s * offs b (x l).1 / 4

/-- **A calm state** with the floor `V`. -/
def Calm (V : ℝ) (x y : Fin n → ℝ × ℝ) : Prop := Rest V x y ∨ Back V x y

/-- Nothing is below the floor. -/
theorem Calm.floor (h : Calm V x y) (j : Fin n) : V ≤ (x j).2 ∧ V ≤ (y j).2 := by
  rcases h with h | h <;> rcases lead_or x j with hj | ⟨b, hj⟩
  · exact ⟨(h.foll j hj).1, (h.foll j hj).2.1⟩
  · have := h.lead b j hj; constructor <;> linarith
  · have := h.foll j hj; constructor <;> linarith
  · obtain ⟨s, s0, -, ⟨o, -⟩, e1, -, e2⟩ := h.lead b j hj
    have := mul_nonneg s0 o
    constructor <;> linarith

theorem Rest.set (h : Rest V x y) (hy : ∀ j, j ≠ i → y' j = y j)
    (hf : Inner n (x i).1 → V ≤ (y' i).2 ∧ ((x i).2 = V → (y' i).2 = V))
    (hl : ∀ b, Leads x b i → (y' i).1 = (x i).1 ∧ V + 1 / 10 ≤ (y' i).2 ∧ (y' i).2 ≤ (x i).2) : Rest V x y' := by
  refine ⟨fun b l hb => ?_, h.low, fun f hi => ?_⟩
  · by_cases hj : l = i
    · subst hj; exact ⟨(h.lead b l hb).1, hl b hb⟩
    · rw [hy l hj]; exact h.lead b l hb
  · by_cases hj : f = i
    · subst hj; exact ⟨(h.foll f hi).1, hf hi⟩
    · rw [hy f hj]; exact h.foll f hi

theorem way_self (a : ℝ × ℝ) (β : ℝ) : partWay a (a.1, 0 + a.2) β = a := by
  unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- **A *Look* while the leaders wait**: the state stays calm, over the same floor, and the target is not higher. -/
theorem rest_look (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (h : Rest V x y) (hi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) : Calm V x y' ∧ (y' i).2 ≤ (x i).2 := by
  obtain ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩ := hL
  obtain ⟨b₀, l₀, hl₀, h₀⟩ := h.low
  have o₀ := (h.lead b₀ l₀ hl₀).1
  have hA := pts_iff hQ
  have stays : y' i = x i → Calm V x y' ∧ (y' i).2 ≤ (x i).2 := fun he => by
    refine ⟨.inl (h.set hy (fun hf => ?_) fun b hb => ?_), by rw [he]⟩
    · rw [he]; exact ⟨(h.foll i hf).1, id⟩
    · have := h.lead b i hb
      rw [he]; exact ⟨rfl, by linarith, le_rfl⟩
  rcases hs with ⟨-, H, hH, ht⟩ | ⟨-, ⟨-, g, hW, ht⟩ | ⟨-, ht⟩⟩
  · -- homecoming
    obtain ⟨h1, h2, -⟩ := (home_iff hA).1 hH
    have k1 := (h2 b₀ l₀ hl₀).2
    rw [o₀, h₀] at k1
    have foll : ∀ f, Inner n (x f).1 → (x f).2 = V := fun f hf => by have := h1 f hf; linarith
    have lead : ∀ b l, Leads x b l → (x l).2 = V + 1 / 10 := fun b l hl => by
      have := (h2 b l hl).2; rw [(h.lead b l hl).1] at this; linarith
    have others : ∀ b l, Leads x b l → l ≠ i → y' l = x l := fun b l hl hj => by
      have a := h.lead b l hl
      have a' := lead b l hl
      rw [hy l hj]; exact Prod.ext a.2.1 (by linarith)
    have still : ∀ b l, Leads x b l → y' l = x l → ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        (0 ≤ offs b (x l).1 ∧ offs b (x l).1 ≤ 2 / 5) ∧ (x l).2 = V + offs b (x l).1 / 4 ∧
          (y' l).1 = b + s * ((x l).1 - b) ∧ (y' l).2 = V + s * offs b (x l).1 / 4 := fun b l hl he => by
      have a := (h.lead b l hl).1
      have a' := lead b l hl
      refine ⟨1, zero_le_one, le_rfl, ?_, ?_, ?_, ?_⟩
      · rw [a]; norm_num
      · rw [a]; linarith
      · rw [he]; ring
      · rw [he, a]; linarith
    rcases ht with ⟨hu, rfl⟩ | ⟨-, b, hb, hw, rfl⟩
    · rw [way_self] at hz
      refine ⟨.inr ⟨fun f hf => ⟨foll f hf, ?_⟩, fun b l hl => still b l hl ?_⟩, by rw [hz]⟩
      · by_cases hj : f = i
        · subst hj; rw [hz]; exact foll f hf
        · rw [hy f hj]; exact (h.foll f hf).2.2 (foll f hf)
      · exact others b l hl fun hj => not_lead (hj ▸ hu) hl
    · have hli : Leads x b i := ⟨hb, hw⟩
      have a := (h.lead b i hli).1
      have a' := lead b i hli
      refine ⟨.inr ⟨fun f hf => ⟨foll f hf, ?_⟩, fun b' l hl => ?_⟩, ?_⟩
      · rw [hy f fun hj => not_lead hf (hj ▸ hli)]; exact (h.foll f hf).2.2 (foll f hf)
      · by_cases hj : l = i
        swap
        · exact still b' l hl (others b' l hl hj)
        subst hj
        obtain rfl := wide_unique hn hl.1 hb hl.2 hw
        refine ⟨1 - β, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
        · rw [a]; norm_num
        · rw [a]; linarith
        · rw [hz]; unfold partWay; simp only; ring
        · rw [hz, a]; unfold partWay; simp only
          have : H + (x l).2 = V := by linarith
          rw [this, a']; ring
      · rw [hz]; unfold partWay; simp only
        have : H + (x i).2 = V := by linarith
        rw [this]
        nlinarith
  · -- complete break
    obtain ⟨h1, -⟩ := (wait_iff hA).1 hW
    have k1 := (h1 b₀ l₀ hl₀).2
    rw [h₀] at k1
    rcases ht with ⟨hu, rfl⟩ | ⟨-, rfl⟩
    · have k2 : g - 1 / 10 + (x i).2 = V := by linarith
      have k3 := (h.foll i hu).1
      have e2 : (y' i).2 = (x i).2 + β * (V - (x i).2) := by rw [hz]; unfold partWay; simp only; rw [k2]
      refine ⟨.inl (h.set hy (fun _ => ⟨?_, fun hv => ?_⟩) fun b hb => absurd hb (not_lead hu)), ?_⟩
      · rw [e2]; nlinarith
      · rw [e2, hv]; ring
      · rw [e2]; nlinarith
    · rw [way_self] at hz; exact stays hz
  rcases ht with ⟨hu, ht⟩ | ⟨-, b, hb, hw, ht⟩
  · -- a follower stays: a leader is far from its base
    rcases ht with ⟨⟨a, -, f, -, hS⟩, -⟩ | ⟨-, rfl⟩
    · exfalso
      have hj : l₀ ≠ i := fun hj => not_lead (hj ▸ hu) hl₀
      have := Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
        (Finset.mem_insert_of_mem (b := (((x i).1, (0 : ℝ)), a)) (hQ.mem hj))
      exact offs_far o₀ (hS.1 b₀ hl₀.1 _ this hl₀.2).1
    · rw [way_self] at hz; exact stays hz
  -- a leader
  have hli : Leads x b i := ⟨hb, hw⟩
  have hi' := h.lead b i hli
  rcases ht with ⟨⟨a, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hmin⟩, hB⟩
  · exact absurd (hS.1 b hb _ (Finset.mem_insert_self _ _) hw).1 (offs_far hi'.1)
  rcases hB with ⟨-, hB⟩ | ⟨ho, -⟩
  swap
  · exact absurd hi'.1 ho
  rcases hB with ⟨-, q', hq', ⟨b', hb', -, hw', -, h5, -⟩, rfl⟩ | ⟨hno, ⟨-, rfl⟩ | ⟨hlow, -⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q').1 hq'
    have a := h.lead b' j ⟨hb', hw'⟩
    have e2 : (y' i).2 = (x i).2 + β * ((x j).2 - (x i).2) := by
      rw [hz]; unfold partWay lower; simp only; ring
    have e1 : (y' i).1 = (x i).1 := by rw [hz]; unfold partWay; simp only; ring
    change (x j).2 - (x i).2 < 0 at h5
    have k : (y' i).2 ≤ (x i).2 := by rw [e2]; nlinarith
    refine ⟨.inl (h.set hy (fun hf => absurd hli (not_lead hf)) fun _ _ => ⟨e1, ?_, k⟩), k⟩
    rw [e2]; nlinarith
  · rw [way_self] at hz; exact stays hz
  · exfalso
    obtain ⟨hq1, hq2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq1
    have k1 := (h.foll j hq2).1
    change (x j).2 - (x i).2 = w at hqw
    have hj : l₀ ≠ i := fun hj => by subst hj; exact hlow (by linarith)
    refine hno ⟨_, hQ.mem hj, b₀, hl₀.1, fun hbb => hj ?_, hl₀.2, o₀, ?_, ?_⟩
    · subst hbb; exact lead_one hn hc hl₀ hli
    · show (x l₀).2 - (x i).2 < 0; linarith
    · show (x l₀).2 - (x i).2 ≤ w + 1 / 10; linarith

/-- A move while the leaders wait. -/
theorem rest_move (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hc' : ∀ j, FCol n (e j) (x' j).1) (h : Rest V x y)
    {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hx : x' i = partWay (x i) (y i) β) (hj : ∀ j, j ≠ i → x' j = x j) :
    Rest V x' y := by
  have e1 : (x' i).1 = (x i).1 + β * ((y i).1 - (x i).1) := by rw [hx]; rfl
  have e2 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hx]; rfl
  refine ⟨fun b l hl => ?_, ?_, fun f hf => ?_⟩
  · have a := h.lead b l (lead_same hn hc' hc hl)
    by_cases hli : l = i
    · subst hli
      have k : (x' l).1 = (x l).1 := by rw [e1, a.2.1]; ring
      rw [k]
      refine ⟨a.1, a.2.1, a.2.2.1, ?_⟩
      rw [e2]; nlinarith [a.2.2.2]
    · rw [hj l hli]; exact a
  · obtain ⟨b, l, hl, hv⟩ := h.low
    refine ⟨b, l, lead_same hn hc hc' hl, ?_⟩
    by_cases hli : l = i
    · subst hli
      have a := h.lead b l hl
      have : (y l).2 = (x l).2 := by linarith
      rw [e2, this, hv]; ring
    · rw [hj l hli]; exact hv
  · have a := h.foll f (inner_same hn hc' hc hf)
    by_cases hfi : f = i
    swap
    · rw [hj f hfi]; exact a
    subst hfi
    have p1 : 0 ≤ (1 - β) * ((x f).2 - V) := mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ β * ((y f).2 - V) := mul_nonneg b0 (by linarith)
    refine ⟨by rw [e2]; linarith, a.2.1, fun hv => ?_⟩
    rw [e2] at hv
    have p3 : β * ((y f).2 - V) = 0 := by linarith
    rcases mul_eq_zero.1 p3 with hb | hb
    · exact a.2.2 (by rw [hb] at hv; linarith)
    · linarith

/-- **A *Look* while the leaders come home**, if one of them is not on its base. -/
theorem back_look (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (h : Back V x y) (hi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) (hne : ∃ b l, Leads x b l ∧ (x l).1 ≠ b) :
    Calm V x y' ∧ (y' i).2 ≤ (x i).2 := by
  obtain ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩ := hL
  have hA := pts_iff hQ
  have hH : HomeAt n (pts Q (x i).1) (V - (x i).2) := by
    refine (home_iff hA).2 ⟨fun f hf => by rw [(h.foll f hf).1], fun b l hl => ?_, hne⟩
    obtain ⟨-, -, -, o, e1, -⟩ := h.lead b l hl
    exact ⟨o, by linarith⟩
  rcases hs with ⟨-, H, hH', ht⟩ | ⟨hno, -⟩
  swap
  · exact absurd ⟨_, hH⟩ hno
  obtain ⟨f₀, hf₀⟩ := inner_ex hn hc
  have k : H + (x i).2 = V := by
    have a := ((home_iff hA).1 hH').1 f₀ hf₀
    have := (h.foll f₀ hf₀).1
    linarith
  rcases ht with ⟨hu, rfl⟩ | ⟨-, b, hb, hw, rfl⟩
  · rw [way_self] at hz
    have he : y' = y := funext fun j => by
      by_cases hj : j = i
      · subst hj; rw [hz, hi]
      · exact hy j hj
    exact ⟨.inr (by rw [he]; exact h), by rw [hz]⟩
  · have hli : Leads x b i := ⟨hb, hw⟩
    obtain ⟨-, -, -, o, e1, -⟩ := h.lead b i hli
    have e2 : (y' i).2 = V + (1 - β) * offs b (x i).1 / 4 := by
      rw [hz]; unfold partWay; simp only; rw [k]; linear_combination (1 - β) * e1
    refine ⟨.inr ⟨fun f hf => ?_, fun b' l hl => ?_⟩, ?_⟩
    · rw [hy f fun hj => not_lead hf (hj ▸ hli)]; exact h.foll f hf
    · by_cases hj : l = i
      swap
      · rw [hy l hj]; exact h.lead b' l hl
      subst hj
      obtain rfl := wide_unique hn hl.1 hb hl.2 hw
      refine ⟨1 - β, by linarith, by linarith, o, e1, ?_, e2⟩
      rw [hz]; unfold partWay; simp only; ring
    · rw [e2, e1]; nlinarith [o.1]

/-- A move while the leaders come home. -/
theorem back_move (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hc' : ∀ j, FCol n (e j) (x' j).1) (h : Back V x y)
    {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hx : x' i = partWay (x i) (y i) β) (hj : ∀ j, j ≠ i → x' j = x j) :
    Back V x' y := by
  have e1 : (x' i).1 = (x i).1 + β * ((y i).1 - (x i).1) := by rw [hx]; rfl
  have e2 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hx]; rfl
  refine ⟨fun f hf => ?_, fun b l hl => ?_⟩
  · have a := h.foll f (inner_same hn hc' hc hf)
    by_cases hfi : f = i
    · subst hfi; exact ⟨by rw [e2, a.1, a.2]; ring, a.2⟩
    · rw [hj f hfi]; exact a
  · have a := h.lead b l (lead_same hn hc' hc hl)
    by_cases hli : l = i
    swap
    · rw [hj l hli]; exact a
    subst hli
    obtain ⟨s, s0, s1, o, a1, a2, a3⟩ := a
    obtain ⟨k, hk⟩ : ∃ k, k = 1 - β * (1 - s) := ⟨_, rfl⟩
    have k0 : s ≤ k := by rw [hk]; nlinarith
    have k1 : k ≤ 1 := by rw [hk]; nlinarith
    have f1 : (x' l).1 = b + k * ((x l).1 - b) := by rw [e1, a2, hk]; ring
    have f2 : offs b (x' l).1 = k * offs b (x l).1 := by rw [f1, offs_scale (s0.trans k0)]
    have f3 : (x' l).2 = V + offs b (x' l).1 / 4 := by rw [f2, e2, a1, a3, hk]; ring
    have f4 : 0 ≤ offs b (x' l).1 ∧ offs b (x' l).1 ≤ 2 / 5 := by
      rw [f2]; exact ⟨mul_nonneg (s0.trans k0) o.1, by nlinarith [o.1, o.2]⟩
    rcases eq_or_lt_of_le (s0.trans k0) with hk0 | hk0
    · have hs0 : s = 0 := le_antisymm (by linarith) s0
      refine ⟨0, le_rfl, zero_le_one, f4, f3, ?_, ?_⟩
      · rw [a2, hs0]; ring
      · rw [a3, hs0]; ring
    · refine ⟨s / k, div_nonneg s0 hk0.le, (div_le_one hk0).2 k0, f4, f3, ?_, ?_⟩
      · rw [a2, f1]; field_simp; ring
      · rw [a3, f2]; field_simp

/-- **One event keeps a calm state calm**, over the same floor, and nothing gets a higher target: as long as in a
homecoming one leader is not on its base. -/
theorem calm_event (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hc' : ∀ j, FCol n (e j) (x' j).1) (h : Calm V x y)
    (hE : Event col x y x' y') (hne : Back V x y → y = x → ∃ b l, Leads x b l ∧ (x l).1 ≠ b)
    (hne' : Back V x y → (∀ b l, Leads x b l → (x l).1 = b) → y = x) :
    Calm V x' y' ∧ ∀ M, (∀ j, (x j).2 ≤ M ∧ (y j).2 ≤ M) → ∀ j, (x' j).2 ≤ M ∧ (y' j).2 ≤ M := by
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hx, hj, rfl⟩ | ⟨i, hi, rfl, hy, hL⟩
  · exact ⟨h, fun _ h => h⟩
  · refine ⟨h.imp (fun h => rest_move hn hc hc' h b0 b1 hx hj) fun h => back_move hn hc hc' h b0 b1 hx hj,
      fun M hM j => ⟨?_, (hM j).2⟩⟩
    by_cases hji : j = i
    · subst hji
      have a := hM j
      rw [hx]; unfold partWay; simp only
      nlinarith [mul_le_mul_of_nonneg_left a.2 b0, mul_le_mul_of_nonneg_left a.1 (sub_nonneg.2 b1)]
    · rw [hj j hji]; exact (hM j).1
  · have key : Calm V x' y' ∧ (y' i).2 ≤ (x' i).2 := by
      rcases h with h | h
      · exact rest_look hn hc h hi hy hL
      · refine back_look hn hc h hi hy hL ?_
        by_contra hno
        push Not at hno
        obtain ⟨b, l, hl, hbl⟩ := hne h (hne' h hno)
        exact hbl (hno b l hl)
    refine ⟨key.1, fun M hM j => ⟨(hM j).1, ?_⟩⟩
    by_cases hji : j = i
    · subst hji; exact key.2.trans (hM j).1
    · rw [hy j hji]; exact (hM j).2

/-! ## The heights of one *Look* of a leader, for every rule -/

/-- What a leader with base `b` can take for `Ξ` is between the lowest follower and `κ + 1/2` above the highest one. -/
theorem good_height {K : Finset (Fin m)} {Ξ lo hi v : ℝ} {q : (ℝ × ℝ) × Fin m} (h : Good K Ξ q)
    (hq : lo ≤ q.1.2 + v ∧ q.1.2 + v ≤ hi) : lo ≤ Ξ + v ∧ Ξ + v ≤ hi + K.card + 1 / 2 := by
  have h1 : (rk K q.2 : ℝ) ≤ K.card := by exact_mod_cast rk_le K q.2
  have h0 : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
  rcases h with h | h
  · rw [← h]; constructor <;> linarith
  · unfold Right row at h; constructor <;> linarith

/-- **The heights of a leader's target.**  All followers are between `lo` and `hi`, all leaders between `lo - 2 κ - 2`
and `hi + κ + 1/2`: then so is the new target, for every rule. -/
theorem look_leader (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) {z : ℝ × ℝ} (hL : Look col x i z) (hl : Leads x b i)
    {lo hi : ℝ} (hf : ∀ f, Inner n (x f).1 → lo ≤ (x f).2 ∧ (x f).2 ≤ hi)
    (hlead : ∀ b l, Leads x b l → lo - 2 * (palette col).card - 2 ≤ (x l).2 ∧ (x l).2 ≤ hi + (palette col).card + 1 / 2) :
    lo - 2 * (palette col).card - 2 ≤ z.2 ∧ z.2 ≤ hi + (palette col).card + 1 / 2 := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have own := hlead b i hl
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (palette col).card := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    rw [hκ]; exact_mod_cast Finset.card_pos.2 ⟨_, mem_palette col i⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (x i).2 := ⟨_, rfl⟩
  rw [← hκ] at own hlead ⊢
  rw [← hv] at own hQ
  suffices H : lo - 2 * κ - 2 ≤ t.2 + v ∧ t.2 + v ≤ hi + κ + 1 / 2 by
    unfold partWay; simp only; rw [← hv]
    constructor
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 H.1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 own.1)]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 H.2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 own.2)]
  have stay : t.2 = 0 → lo - 2 * κ - 2 ≤ t.2 + v ∧ t.2 + v ≤ hi + κ + 1 / 2 := fun h => by
    rw [h, zero_add]; exact own
  obtain ⟨f₀, hf₀⟩ := inner_ex hn hc
  have hlh : lo ≤ hi := (hf f₀ hf₀).1.trans (hf f₀ hf₀).2
  -- followers and leaders in the view
  have fol : ∀ q ∈ tidy n Q, Foll n q.1.1 → lo ≤ q.1.2 + v ∧ q.1.2 + v ≤ hi := fun q hq hqf => by
    obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    have := hf j h2
    show lo ≤ (x j).2 - v + v ∧ (x j).2 - v + v ≤ hi
    rw [sub_add_cancel]; exact this
  have lea : ∀ q ∈ Q, ∀ b', Base n b' → Wide q.1.1 b' → lo - 2 * κ - 2 ≤ q.1.2 + v ∧ q.1.2 + v ≤ hi + κ + 1 / 2 :=
    fun q hq b' hb' hw' => by
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      have := hlead b' j ⟨hb', hw'⟩
      show _ ≤ (x j).2 - v + v ∧ (x j).2 - v + v ≤ _
      rw [sub_add_cancel]; exact this
  -- a height of a reading or of a service
  have xi : ∀ {Ξ : ℝ} {q}, q ∈ tidy n Q → Foll n q.1.1 → Good (palette col) Ξ q → lo ≤ Ξ + v ∧ Ξ + v ≤ hi + κ + 1 / 2 :=
    fun hq hqf hg => by rw [hκ]; exact good_height hg (fol _ hq hqf)
  have sig : ∀ {Ξ : ℝ}, (lo ≤ Ξ + v ∧ Ξ + v ≤ hi + κ + 1 / 2) → SignalStep σ n (palette col) (tidy n Q) b (x i).1 Ξ t →
      lo - 2 * κ - 2 ≤ t.2 + v ∧ t.2 + v ≤ hi + κ + 1 / 2 := by
    intro Ξ hΞ h
    have point : ∀ q ∈ tidy n Q, Todo n (palette col) b Ξ q → t = sigOf n (palette col) b Ξ q →
        lo - 2 * κ - 2 ≤ t.2 + v ∧ t.2 + v ≤ hi + κ + 1 / 2 := by
      intro q hq hd ht
      obtain ⟨h1, h2⟩ := tidy_inner hn hq hd.1
      obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
      have ho : OnCol n (x j).1 := by
        rcases hc j with ⟨hb', hw'⟩ | ⟨-, e'⟩
        · exact absurd hw' (h2 _ hb')
        · exact ⟨e j, (e j).isLt, e'⟩
      have k := (sig_disc (Ξ := Ξ) hl.1 ho hd.2.1 hd.1 (rk_pos (mem_palette col j)) (rk_le _ _)).1
      have k' : Ξ - 1 / 3 ≤ (sigOf n (palette col) b Ξ (lower v x j, col j)).2 := by
        unfold sigOf sig; simp only
        have := Real.sin_le_one (ang n (palette col).card b (lower v x j).1 (rk (palette col) (col j)))
        linarith
      change (sigOf n (palette col) b Ξ (lower v x j, col j)).2 ≤ Ξ at k
      rw [ht]; constructor <;> linarith
    rcases h with ⟨-, ⟨-, q, hq, hd, -, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, q, hq, hd, -, ht⟩ | ⟨-, ht⟩⟩
    · exact point q hq hd ht
    · exact stay (by rw [ht])
    · exact point q hq hd ht
    · rw [ht]; constructor <;> linarith
  have old : Three.BreakMove σ n Q b (x i).1 t → lo - 2 * κ - 2 ≤ t.2 + v ∧ t.2 + v ≤ hi + κ + 1 / 2 := by
    rintro ⟨w, ⟨⟨q, hq, hqf, hqw⟩, -⟩, h⟩
    have kw := fol q hq hqf
    rw [hqw] at kw
    rcases h with ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, l, hlQ, ⟨⟨b', hb', -, hw', -⟩, -⟩, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩⟩
    · exact stay (by rw [ht])
    · exact stay (by rw [ht])
    · rw [ht]; exact lea l hlQ b' hb' hw'
    · rw [ht]; constructor <;> linarith
    · exact stay (by rw [ht])
  rcases hs with ⟨-, H, hH, ht⟩ | ⟨-, ⟨-, g, -, ht⟩ | ⟨-, ht⟩⟩
  · rcases ht with ⟨hu, -⟩ | ⟨-, b', -, -, rfl⟩
    · exact absurd hl (not_lead hu)
    · have hA : ∀ p, p ∈ pts Q (x i).1 ↔ ∃ j, p = ((x j).1, (x j).2 - (x i).2) := pts_iff (by rw [← hv]; exact hQ)
      have a := ((home_iff hA).1 hH).1 f₀ hf₀
      have := hf f₀ hf₀
      rw [← hv] at a
      show _ ≤ H + v ∧ H + v ≤ _
      constructor <;> linarith
  · rcases ht with ⟨hu, -⟩ | ⟨-, rfl⟩
    · exact absurd hl (not_lead hu)
    · exact stay rfl
  rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl (not_lead hu)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases ht with ⟨-, ht⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, -⟩, hB⟩
  · -- the rules of a sound view
    rcases ht with ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, Ξ, ⟨hR, -⟩, ht⟩ | ⟨-, ⟨-, Ξ, ⟨hG, q, hq, hqf, -⟩, ht⟩ | ⟨-, ht⟩⟩⟩⟩⟩
    · exact stay (by rw [ht])
    · exact old ht
    · rcases ht with ⟨-, Ξ, ⟨-, hS⟩, ht⟩ | ⟨-, ht⟩
      · obtain ⟨f, hfi, hfo⟩ := own_foll hn hc hl.1
        have hj : f ≠ i := fun hj => not_lead hfi (hj ▸ hl)
        have hm := inner_tidy (hQ.mem hj) hfi
        exact sig (xi hm hfi.foll (hS.1 _ hm hfi.foll hfo)) ht
      · exact stay (by rw [ht])
    · obtain ⟨q, hq, hqf, hqr⟩ := hR.1.1.1
      have hΞ := xi hq hqf (.inr hqr)
      have top : t = (b', Ξ) → lo - 2 * κ - 2 ≤ t.2 + v ∧ t.2 + v ≤ hi + κ + 1 / 2 := fun ht => by
        rw [ht]; constructor <;> linarith
      rcases ht with ⟨-, ht⟩ | ⟨-, ⟨-, k, ⟨q', hq', hqf', rfl, ho⟩, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩
      · exact top ht
      · have a := fol q' hq' hqf'
        rw [ht]
        unfold off at ho
        rcases ho with ⟨-, ho⟩ | ⟨-, ho⟩ <;> constructor <;> linarith
      · exact top ht
      · exact stay (by rw [ht])
    · have hΞ := xi hq hqf (hG q hq hqf)
      rcases ht with ⟨-, ht⟩ | ⟨-, ht⟩
      · exact sig hΞ ht
      · rw [ht]; constructor <;> linarith
    · exact old ht
  · -- the break of the seventh revision
    have kw := fol q hq hqf
    rw [hqw] at kw
    unfold BreakAt at hB
    rw [← hκ] at hB
    rcases hB with ⟨-, ⟨-, l, hlQ, ⟨b'', hb'', -, hw'', -⟩, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ |
      ⟨-, ⟨-, ht⟩ | ⟨hd, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩
    · rw [ht]; exact lea l hlQ b'' hb'' hw''
    · exact stay (by rw [ht])
    · exact stay (by rw [ht])
    · exact stay (by rw [ht])
    · exact stay (by rw [ht])
    · rw [not_le] at hd
      rw [ht]; constructor <;> linarith

/-- An idle state with a complete break is calm. -/
theorem rest_of_wait (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) {h : ℝ} (hW : WaitAt n (Finset.univ.image x) h) :
    Rest (h - 1 / 10) x x := by
  obtain ⟨h1, h2⟩ := (wait_iff (image_iff x)).1 hW
  refine ⟨fun b l hl => ?_, ?_, fun f hf => ?_⟩
  · have := h1 b l hl; exact ⟨this.1, rfl, by linarith, le_rfl⟩
  · obtain ⟨b, hb⟩ := exists_base n
    obtain ⟨k, hk, rfl⟩ := base_index (by omega : 0 < n) hb
    have hcl := hc (e.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at hcl
    rcases hcl with ⟨-, hw⟩ | ⟨hnb, -⟩
    · have := h1 _ _ ⟨hb, hw⟩
      exact ⟨_, _, ⟨hb, hw⟩, by linarith⟩
    · exact absurd hb hnb
  · have := h2 f hf; exact ⟨by linarith, by linarith, id⟩

end states

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- The places in folded grid units. -/
abbrev plc (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Fin w.1.n → ℝ × ℝ :=
  shape w.1.n α c (r.posAt t)

/-- The targets in folded grid units. -/
abbrev tgt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Fin w.1.n → ℝ × ℝ :=
  shape w.1.n α c (aimAt r t)

/-- **One event of a run in a frame, in folded units.** -/
theorem run_units (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) :
    Event w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) := by
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  rcases (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, -, hσ, b0, b1, hz, -, hD⟩
  · exact .inl ⟨by unfold plc; rw [hp], by unfold tgt; rw [hg]⟩
  · obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
    refine .inr (.inl ⟨i, β, b0, b1, ?_, fun j hj => ?_, by unfold tgt; rw [hg]⟩)
    · unfold plc tgt shape
      rw [hp, Function.update_self]
      exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
    · unfold plc shape; rw [hp, Function.update_of_ne hj]
  · obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hD
    refine .inr (.inr ⟨i, by unfold plc tgt shape; rw [hi], by unfold plc; rw [hp], fun j hj => ?_,
      Q, σ, β, s, hQ, hs, b0, b1, ?_⟩)
    · unfold tgt shape; rw [hg, Function.update_of_ne hj]
    · have e1 : tgt r α c (t + 1) i = partWay (plc r α c t i) (spot w.1.n α c 0 D) β := by
        unfold plc tgt shape
        rw [hg, Function.update_self]
        exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz
      rw [e1, ← eD]
      congr 1
      unfold plc shape spot
      refine Prod.ext rfl ?_
      simp only; ring

/-- A robot stays in its cell of the frame. -/
theorem cells_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {e : Fin w.1.n ≃ Fin w.1.n}
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((r.posAt t i 0 - c) / α)) ∧
      FCol w.1.n (e i) (fold w.1.n ((aimAt r t i 0 - c) / α))) :
    ∀ j, FCol w.1.n (e j) (plc r α c (t + 1) j).1 := by
  rcases (run_event hr (fun a b e => hFr.inj hn (congrArg (fun q : P => q 0) e))).1 with
    ⟨hp, -⟩ | ⟨i, q, hq, hp, -⟩ | ⟨i, z, -, -, -, -, -, hp, -⟩
  · intro j; unfold plc shape; rw [hp]; exact (he j).1
  · intro j
    show FCol w.1.n (e j) (fold w.1.n ((r.posAt (t + 1) j 0 - c) / α))
    rw [hp]
    by_cases hj : j = i
    · subst hj
      obtain ⟨β, h0, h1, eq⟩ := Two.Pre.seg hq
      rw [Function.update_self, eq 0]
      exact plane_between hn hFr.1 (he j).1 (he j).2 (on_way h0 h1)
    · rw [Function.update_of_ne hj]; exact (he j).1
  · intro j; unfold plc shape; rw [hp]; exact (he j).1

/-- Two points in one cell with the same folded place are equal. -/
theorem point_of_shape {n : ℕ} (hn : 5 ≤ n) (hα : 0 < α) {k : ℕ} (hk : k < n) {p q : P}
    (hp : FCol n k (fold n ((p 0 - c) / α))) (hq : FCol n k (fold n ((q 0 - c) / α)))
    (h : spot n α c 0 p = spot n α c 0 q) : p = q := by
  have h1 : fold n ((p 0 - c) / α) = fold n ((q 0 - c) / α) := congrArg Prod.fst h
  have h2 : (p 1 - 0) / α = (q 1 - 0) / α := congrArg Prod.snd h
  have h3 := Six.Service.fold_sub hn hk hp hq
  rw [h1, sub_self] at h3
  have h4 : (q 0 - c) / α = (p 0 - c) / α := by linarith
  rw [div_left_inj' hα.ne'] at h2 h4
  ext j
  fin_cases j
  · show p 0 = q 0; linarith
  · show p 1 = q 1; linarith

/-- **A finished homecoming is a clean state**: all robots on one row, the leaders on their bases, all at their targets. -/
theorem clean_home {n m : ℕ} (hn : 5 ≤ n) {col : Fin n → Fin m} (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {p g : Fin n → P} (hFr : Framed α c p g) {V : ℝ}
    (h : Back V (shape n α c p) (shape n α c g)) (hb : ∀ b l, Leads (shape n α c p) b l → (shape n α c p l).1 = b)
    (hg : shape n α c g = shape n α c p) : Clean α c p g col := by
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have hgp : g = p := funext fun j =>
    point_of_shape hn hα (e j).isLt (he j).2 (he j).1 (congrFun hg j)
  subst hgp
  have hlev : ∀ j, (shape n α c g j).2 = V := fun j => by
    rcases lead_or (shape n α c g) j with hj | ⟨b, hj⟩
    · exact (h.foll j hj).1
    · obtain ⟨-, -, -, -, e1, -⟩ := h.lead b j hj
      rw [e1, hb b j hj]
      have : offs b b = 0 := by unfold offs; split_ifs with h0 <;> simp [h0]
      rw [this]; ring
  have hrow : ∀ i j, g i 1 = g j 1 := fun i j => by
    have : (g i 1 - 0) / α = (g j 1 - 0) / α := (hlev i).trans (hlev j).symm
    rw [div_left_inj' hα.ne'] at this
    linarith
  obtain ⟨L, R, k, hk⟩ := Two.OnRow.start hn hx hrow
  refine Six.Service.clean_row hn h2 htw hk ⟨hα, ?_⟩
  -- every robot is on an equidistant place
  have centre : ∀ i, ∃ j : Fin n, (g i 0 - c) / α = ((j : ℕ) : ℝ) - half n := fun i => by
    obtain ⟨j, hj, hjc⟩ := cell_centre hn (e i).isLt (he i).1
    refine ⟨⟨j, hj⟩, ?_⟩
    have h3 := Six.Service.fold_sub hn (e i).isLt (he i).1 hjc
    have h4 : fold n ((j : ℝ) - half n) = fold n ((g i 0 - c) / α) := by
      rcases (he i).1 with ⟨b1, w1⟩ | ⟨b1, w1⟩
      · have a1 : fold n ((g i 0 - c) / α) = ((e i : ℕ) : ℝ) - half n := hb _ i ⟨b1, w1⟩
        rcases hjc with ⟨-, w2⟩ | ⟨b2, -⟩
        · rw [a1]; exact lead_centre hn b1 w2
        · exact absurd b1 b2
      · rcases hjc with ⟨b2, -⟩ | ⟨-, w2⟩
        · exact absurd b2 b1
        · rw [w1, w2]
    rw [h4, sub_self] at h3
    show _ = (j : ℝ) - half n
    linarith
  choose q hq using centre
  have hinj : Function.Injective q := fun i j hij => hx (by
    have : (g i 0 - c) / α = (g j 0 - c) / α := by rw [hq, hq, hij]
    rw [div_left_inj' hα.ne'] at this
    show g i 0 = g j 0
    linarith)
  intro i hi
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨i, hi⟩
  exact ⟨g j, Finset.mem_image_of_mem _ (Finset.mem_univ j), by rw [hq j, hj]⟩

/-- **A calm state stays calm until the first clean state**, over the same floor, and no place or target rises above a
bound that holds. -/
theorem calm_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} {V : ℝ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (h : Calm V (plc r α c t) (tgt r α c t))
    (hC : ¬ Clean α c (r.posAt t) (aimAt r t) w.1.col) :
    Calm V (plc r α c (t + 1)) (tgt r α c (t + 1)) ∧ ∀ M, (∀ j, (plc r α c t j).2 ≤ M ∧ (tgt r α c t j).2 ≤ M) →
      ∀ j, (plc r α c (t + 1) j).2 ≤ M ∧ (tgt r α c (t + 1) j).2 ≤ M := by
  obtain ⟨-, e, he⟩ := id hFr
  have hE := run_units hr hn h2 hFr
  have hc' := cells_succ hr hn hFr he
  -- in a homecoming with all leaders on their bases all robots are at their targets
  have idle : Back V (plc r α c t) (tgt r α c t) → (∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) →
      tgt r α c t = plc r α c t := fun hB hb => funext fun j => by
    rcases lead_or (plc r α c t) j with hj | ⟨b, hj⟩
    · have a := hB.foll j hj
      refine Prod.ext ?_ (a.2.trans a.1.symm)
      rcases (he j).1 with ⟨b1, w1⟩ | ⟨b1, w1⟩
      · exact absurd w1 (hj _ b1)
      · rcases (he j).2 with ⟨b2, -⟩ | ⟨-, w2⟩
        · exact absurd b2 b1
        · exact w2.trans w1.symm
    · obtain ⟨s, -, -, -, e1, e2, e3⟩ := hB.lead b j hj
      have hbj := hb b j hj
      have h0 : offs b (plc r α c t j).1 = 0 := by rw [hbj]; unfold offs; split_ifs with h0 <;> simp [h0]
      refine Prod.ext ?_ ?_
      · rw [e2, hbj]; ring
      · rw [e3, e1, h0]; ring
  refine calm_event hn (fun j => (he j).1) hc' h hE (fun hB hyx => ?_) idle
  by_contra hno
  push Not at hno
  exact hC (clean_home hn h2 w.2.2.2 hFr hB hno hyx)

/-- **After a calm state there is no drift**: until the first clean state all places and targets stay between the floor
and any bound of the heights at time `s`. -/
theorem calm_span (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s : ℕ} {V M : ℝ}
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (h : Calm V (plc r α c s) (tgt r α c s))
    (hM : ∀ j, (plc r α c s j).2 ≤ M ∧ (tgt r α c s j).2 ≤ M) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → ¬ Clean α c (r.posAt u) (aimAt r u) w.1.col) → Calm V (plc r α c t) (tgt r α c t) ∧
        ∀ j, (V ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ M) ∧ V ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ M := by
  have key : ∀ t ≥ s, (∀ u, s ≤ u → u < t → ¬ Clean α c (r.posAt u) (aimAt r u) w.1.col) →
      Calm V (plc r α c t) (tgt r α c t) ∧ ∀ j, (plc r α c t j).2 ≤ M ∧ (tgt r α c t j).2 ≤ M := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨h, hM⟩
    | succ t ht ih =>
      intro hC
      obtain ⟨h1, h2'⟩ := ih fun u hu hut => hC u hu (by omega)
      have := calm_succ hr hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr t ht) h1 (hC t ht (by omega))
      exact ⟨this.1, this.2 M h2'⟩
  intro t ht hC
  obtain ⟨h1, h2'⟩ := key t ht hC
  exact ⟨h1, fun j => ⟨⟨(h1.floor j).1, (h2' j).1⟩, (h1.floor j).2, (h2' j).2⟩⟩

/-! ## What is left: the time before the first complete break -/

/-- The break is complete at time `t`, as far as the places show. -/
def Complete (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h

end runs

/-- **Part 1**, REFUTED (`SevenLowLooks.not_firstTargets`): before the first clean state and before the first complete break
no target of a
*follower* is more than `κ + 4/5` grid units below the lowest robot of the start, or more than `1/2` above the highest. -/
def FirstTargets : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ lo hi : ℝ, (∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi) →
  ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ Complete r α c s) →
    ∀ f, Inner w.1.n (plc r α c t f).1 →
      lo - ((palette w.1.col).card + 4 / 5) * α ≤ aimAt r t f 1 ∧ aimAt r t f 1 ≤ hi + 1 / 2 * α

/-- **Part 2**, PROVED (`SevenEvenClimb.trueBreaks`): the first complete break before a clean state is not transient: no
pending move spoils
it, that is, the state is `Rest` over some floor. -/
def TrueBreaks : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ t, (∀ s ≤ t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) → (∀ s < t, ¬ Complete r α c s) → Complete r α c t →
    ∃ V, Rest V (plc r α c t) (tgt r α c t)

section assembly

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- The state before the first complete break: followers between `A` and `B`, leaders between `A - 2 κ - 2` and
`B + κ + 1/2`. -/
def Early (r : SepERun (axesAt δ) program w.1 w.junk) (α c A B : ℝ) (t : ℕ) : Prop :=
  (∀ f, Inner w.1.n (plc r α c t f).1 →
    (A ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ B) ∧ A ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ B) ∧
  ∀ b l, Leads (plc r α c t) b l →
    (A - 2 * (palette w.1.col).card - 2 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ B + (palette w.1.col).card + 1 / 2) ∧
    A - 2 * (palette w.1.col).card - 2 ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ B + (palette w.1.col).card + 1 / 2

theorem between {a p q β A B : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (ha : a = p + β * (q - p)) (hp : A ≤ p ∧ p ≤ B)
    (hq : A ≤ q ∧ q ≤ B) : A ≤ a ∧ a ≤ B := by
  subst ha
  constructor
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 hq.1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hp.1)]
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 hq.2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hp.2)]

/-- **One event before the first complete break**, if the targets of the followers stay in their range. -/
theorem early_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    {A B : ℝ} (hFr : Framed α c (r.posAt t) (aimAt r t)) (h : Early r α c A B t)
    (hf : ∀ f, Inner w.1.n (plc r α c (t + 1) f).1 → A ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ B) :
    Early r α c A B (t + 1) := by
  obtain ⟨-, e, he⟩ := id hFr
  have hc : ∀ j, FCol w.1.n (e j) (plc r α c t j).1 := fun j => (he j).1
  obtain ⟨h1, h3⟩ := h
  rcases run_units hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hL⟩
  · unfold Early; rw [hx, hy]; exact ⟨h1, h3⟩
  · have hc' := cells_succ hr hn hFr he
    refine ⟨fun f hfi => ⟨?_, hf f hfi⟩, fun b l hl => ?_⟩
    · have a := h1 f (inner_same hn hc' hc hfi)
      by_cases hji : f = i
      · subst hji; exact between b0 b1 (by rw [hx]; rfl) a.1 a.2
      · rw [hj f hji]; exact a.1
    · have a := h3 b l (lead_same hn hc' hc hl)
      rw [hy]
      refine ⟨?_, a.2⟩
      by_cases hji : l = i
      · subst hji; exact between b0 b1 (by rw [hx]; rfl) a.1 a.2
      · rw [hj l hji]; exact a.1
  · refine ⟨fun f hfi => ⟨?_, hf f hfi⟩, fun b l hl => ?_⟩
    · rw [hx] at hfi ⊢; exact (h1 f hfi).1
    · rw [hx] at hl ⊢
      refine ⟨(h3 b l hl).1, ?_⟩
      by_cases hji : l = i
      · subst hji
        exact look_leader hn hc hL hl (fun f hfi => (h1 f hfi).1) fun b l hl => (h3 b l hl).1
      · rw [hy l hji]; exact (h3 b l hl).2

/-- **`Span` from the two open parts.** -/
theorem span_of (hT : FirstTargets) (hB : TrueBreaks) : Span := by
  intro δ hδ w hn h2 r hr α c hF lo hi h0 t hC
  have hα := hF.1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (palette w.1.col).card := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Nat.cast_nonneg _
  have hg : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  have hF0 : Framed α c (r.posAt 0) (aimAt r 0) := by
    rw [start_at hr, hg]; exact framed_of_vert hn hF fun _ => rfl
  have hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t) := fun t =>
    p2_frame δ hδ w r hr hn h2 α c 0 hF0 t (Nat.zero_le t)
  set A := lo / α - κ - 4 / 5 with hA
  set B := hi / α + 1 / 2 with hBd
  have unit : ∀ q : P, (spot w.1.n α c 0 q).2 = q 1 / α := fun q => by
    show (q 1 - 0) / α = _; rw [sub_zero]
  -- the range of the followers' targets before the first complete break
  have fol : ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ Complete r α c s) →
      ∀ f, Inner w.1.n (plc r α c t f).1 → A ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ B := by
    intro t ht f hf
    have a := hT δ hδ w hn h2 r hr α c hF lo hi h0 t ht f hf
    rw [← hκ] at a
    have e1 : (tgt r α c t f).2 = aimAt r t f 1 / α := unit _
    rw [e1, le_div_iff₀ hα, div_le_iff₀ hα, hA, hBd]
    have l1 : lo / α * α = lo := div_mul_cancel₀ _ hα.ne'
    have l2 : hi / α * α = hi := div_mul_cancel₀ _ hα.ne'
    constructor <;> nlinarith [a.1, a.2]
  have key : ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) →
      (Early r α c A B t ∧ ∀ s < t, ¬ Complete r α c s) ∨ ∃ V, A - 2 * κ - 2 - 1 / 10 ≤ V ∧
        Calm V (plc r α c t) (tgt r α c t) ∧
          ∀ j, (plc r α c t j).2 ≤ B + κ + 1 / 2 ∧ (tgt r α c t j).2 ≤ B + κ + 1 / 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      have pl : ∀ j, lo / α ≤ (plc r α c 0 j).2 ∧ (plc r α c 0 j).2 ≤ hi / α := fun j => by
        have e1 : (plc r α c 0 j).2 = r.posAt 0 j 1 / α := unit _
        rw [e1, start_at hr, div_le_div_iff_of_pos_right hα, div_le_div_iff_of_pos_right hα]
        exact h0 j
      have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [hg, start_at hr]
      refine .inl ⟨⟨fun f _ => ?_, fun b l _ => ?_⟩, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
      · have := pl f; rw [ta]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · have := pl l; rw [ta, ← hκ]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    | succ t ih =>
      intro hC
      have step : ∀ V, A - 2 * κ - 2 - 1 / 10 ≤ V → Calm V (plc r α c t) (tgt r α c t) →
          (∀ j, (plc r α c t j).2 ≤ B + κ + 1 / 2 ∧ (tgt r α c t j).2 ≤ B + κ + 1 / 2) →
          ∃ V, A - 2 * κ - 2 - 1 / 10 ≤ V ∧ Calm V (plc r α c (t + 1)) (tgt r α c (t + 1)) ∧
            ∀ j, (plc r α c (t + 1) j).2 ≤ B + κ + 1 / 2 ∧ (tgt r α c (t + 1) j).2 ≤ B + κ + 1 / 2 :=
        fun V hV hc hM => by
          have := calm_succ hr hn h2 (hFr t) hc (hC t (by omega))
          exact ⟨V, hV, this.1, this.2 _ hM⟩
      rcases ih fun s hs => hC s (by omega) with ⟨hE, hW⟩ | ⟨V, hV, hc, hM⟩
      swap
      · exact .inr (step V hV hc hM)
      by_cases hN : Complete r α c t
      · -- the first complete break
        obtain ⟨V, hR⟩ := hB δ hδ w hn h2 r hr α c hF t (fun s hs => hC s (by omega)) hW hN
        obtain ⟨b, l, hl, hv⟩ := hR.low
        have a := (hE.2 b l hl).1.1
        rw [← hκ] at a
        refine .inr (step V (by linarith) (.inl hR) fun j => ?_)
        rcases lead_or (plc r α c t) j with hj | ⟨b, hj⟩
        · have := hE.1 j hj; constructor <;> linarith [this.1.2, this.2.2]
        · have := hE.2 b j hj; rw [← hκ] at this; exact ⟨this.1.2, this.2.2⟩
      · have hW' : ∀ s < t + 1, ¬ Complete r α c s := fun s hs => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
          · exact hW s h
          · exact hN
        exact .inl ⟨early_succ hr hn h2 (hFr t) hE (fol (t + 1) fun s hs => ⟨hC s hs, hW' s hs⟩), hW'⟩
  -- back to the plane
  intro i
  have fin : A - 2 * κ - 2 - 1 / 10 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 ≤ B + κ + 1 / 2 := by
    rcases key t hC with ⟨hE, -⟩ | ⟨V, hV, hc, hM⟩
    · rcases lead_or (plc r α c t) i with hj | ⟨b, hj⟩
      · have := (hE.1 i hj).2; constructor <;> linarith
      · have := (hE.2 b i hj).2; rw [← hκ] at this; constructor <;> linarith
    · exact ⟨hV.trans (hc.floor i).2, (hM i).2⟩
  have e1 : (tgt r α c t i).2 = aimAt r t i 1 / α := unit _
  rw [e1, hA, hBd, le_div_iff₀ hα, div_le_iff₀ hα] at fin
  have l1 : lo / α * α = lo := div_mul_cancel₀ _ hα.ne'
  have l2 : hi / α * α = hi := div_mul_cancel₀ _ hα.ne'
  rw [← hκ]
  constructor <;> nlinarith [fin.1, fin.2]

/-- **`Span` for the starts with a complete break**, no hypothesis on the run: if all leaders wait at the start, then until
the first clean state no target is more than `1/10` grid unit below the lowest robot of the start, and none is above the
highest. -/
theorem span_of_waiting_start (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hW : Complete r α c 0)
    {lo hi : ℝ} (h0 : ∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi) (t : ℕ)
    (hC : ∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) (i : Fin w.1.n) :
    lo - 1 / 10 * α ≤ aimAt r t i 1 ∧ aimAt r t i 1 ≤ hi := by
  have hα := hF.1
  have hg : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  have hF0 : Framed α c (r.posAt 0) (aimAt r 0) := by
    rw [start_at hr, hg]; exact framed_of_vert hn hF fun _ => rfl
  obtain ⟨-, e, he⟩ := id hF0
  have unit : ∀ q : P, (spot w.1.n α c 0 q).2 = q 1 / α := fun q => by
    show (q 1 - 0) / α = _; rw [sub_zero]
  have pl : ∀ j, lo / α ≤ (plc r α c 0 j).2 ∧ (plc r α c 0 j).2 ≤ hi / α := fun j => by
    have e1 : (plc r α c 0 j).2 = r.posAt 0 j 1 / α := unit _
    rw [e1, start_at hr, div_le_div_iff_of_pos_right hα, div_le_div_iff_of_pos_right hα]
    exact h0 j
  have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [hg, start_at hr]
  obtain ⟨h, hW⟩ := hW
  have hR := rest_of_wait hn (fun j => (he j).1) hW
  obtain ⟨b, l, -, hv⟩ := hR.low
  have hV := (pl l).1
  have a := ((calm_span hδ hr hn h2 (M := hi / α) hF0 (.inl (by rw [ta]; exact hR))
    (fun j => by rw [ta]; exact ⟨(pl j).2, (pl j).2⟩) t (Nat.zero_le t) fun u _ hu => hC u hu).2 i).2
  have e1 : (tgt r α c t i).2 = aimAt r t i 1 / α := unit _
  rw [e1, le_div_iff₀ hα, div_le_div_iff_of_pos_right hα] at a
  refine ⟨?_, a.2⟩
  have l1 : lo / α * α = lo := div_mul_cancel₀ _ hα.ne'
  nlinarith [a.1]

end assembly

end SevenSpan

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
