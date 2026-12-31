module

public import MobilityMatters.Survey.Separation.Async.SevenHeightBreak

@[expose] public section

/-!
# Seventh revision for `separation/async`: the first phase ends (odd `n ≥ 7`)

Hub task 7253.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey
row is booked.

**`SevenColumnFixed.ColumnFixed` stays open**: a view of the final phase ends the statements, and nothing is proved about what follows it.

The setting of the theorems about runs: odd `n ≥ 7`, two or more colours, every admitted run (`EAdmitted`) in a frame (`Framed`), from a
dropped row `ρ` (`Dropped`, time `s`); for `dropped_ends` also the size bound `2 α half n ≤ width + 2 height`.  These are **hypotheses**, and no
example run that meets all of them is given.  `dropped_ends` does not assume `SevenColumnHeight.Open`.  `Phase` and `returns_le` are about the time
in which the start is not over, no view of the final phase occurs and no follower at distance 3 or more from the middle column is called
(`FarCall`).  Heights are in units of the spacing; `epochs` is `epochs δ w.1`.

| source | Lean | status |
|---|---|---|
| ours, item 3 of the brief: from a dropped row the start is over near the row within `1021` times `epochs` epochs, or a view of the final phase occurs | `SevenFirstPhase.dropped_ends` | PROVED for odd `n ≥ 7` (hypotheses: `Framed`, `Dropped`, size bound) |
| ours, item 2: after the first epoch the leader breaks at most 12 times after a good look | `SevenFirstPhase.returns_le` | PROVED for odd `n ≥ 7` (hypotheses: `Framed`, `Dropped`; up to `T` not over, no view of the final phase, no far call) |
| ours, item 1: what a break after a good look uses up, after the first epoch: a follower at distance 1 or 2 changes its class | `SevenFirstPhase.Phase.break_changes` | PROVED (in a `Phase`) |
| ours: at most 12 class changes are possible | `SevenFirstPhase.change_le`, `change_mono` | PROVED |
| ours: no `2 N + 4` epochs without a class change, while the leader is not out of reach (`Dark`), `3 κ + 3 ≤ N min (δ/α) (1/10)` | `SevenFirstPhase.Phase.stretch`, `changes` | PROVED (in a `Phase`) |
| ours: a leader out of reach ends the start within `3 N + 5` epochs | `SevenFirstPhase.Phase.dark_ends` | PROVED (as a contradiction with a `Phase`) |
| ours: no break is complete before the start is over near the row | `SevenFirstPhase.phase_of` | PROVED (while no view of the final phase and no far call occurs) |
| ours: **in the first epoch** the number of returns seems to have no bound that depends on `n`, the colours and `δ/α` only | | NOT PROVED, not stated in Lean: scripted runs outside Lean, from a chosen state `Dropped`; see below |
| ours, task 7208: from a dropped row and a state `Rest`, over near the row, or `Gone`, or `Fixed` | `SevenColumnFixed.ColumnFixed` | **OPEN**, not used here |

## The proof

* **One height.**  After one epoch the followers at distance 3 or more rest (`far_rest`), since without a far call none of them gets a new
  target.  Their greatest height `Z` (`Top`) is then the height of all sound views and of all calls (`snd_top`, `call_top`).
* **Classes.**  A follower at distance 1 or 2 is at `Z`, between `Z` and its right row, on this row, or below it (`cls`, 0 to 3).  Followers only
  fall, so the class only goes up: at most `4 * 3 = 12` changes.  A good look depends on the classes only (`sees_fall`), so it lasts until one changes.
* **No change for long.**  A leader with good views for two epochs has a service in order, targets included, and the start is over (`good_ends`).
  A homecoming ends in a good view (`home_ends`).  Without a good view the leader goes down or out, until it is out of reach (`bad_ends`).
* **Out of reach** (`dark_ends`).  No later view is sound; after one epoch the followers rest and the break ends as in
  `SevenHeightBreak.still_ends`.
* **Sum.**  `13 (2 N + 4) + 1` epochs up to a far call or a leader out of reach, with `N = 30 * epochs`; then `dark_ends`, or
  `SevenHeightBreak.far_call_ends` with `93 * epochs`.

## The search that came first

* **A scripted run** (own transcription of the program; equality by images modulo a 61-bit prime, order by long doubles; `n = 9`, 3 colours,
  least move `1/50`), from a state `Dropped` with old targets: for `N = 1, 1000, 10000` the leader returns `N + 2` times before a far call, all in the first
  epoch.  This suggests, without a proof, that a return uses up no fixed amount of height, and that `returns_le` needs the first epoch to be over.  It is not known
  that a run from the start of the program reaches this state.
* **Random runs** (`n = 7, 9, 11`, about 5 minutes): at most one return in a run, none after the first epoch from a dropped row, and never a
  break after a good look without a class change.  This is a random sample with rounded numbers and weak evidence.
  `SevenPhi.bad_run` is a run for even `n` and was not tried.

The theorems do not use the search.

## What is left (a flat list)

1. **A view of the final phase** (`FinX`) before the start is over: nothing is proved about what follows.
2. `ColumnFixed` for odd `n ≥ 7` needs 1.
3. `n = 5` (no followers `±3`) and even `n`: not covered.
4. The unbounded number of returns in the first epoch as a Lean theorem.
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

namespace SevenFirstPhase

open SevenColumnHeight SevenHeightBreak

section abstract

/-! ## The classes of the followers under one height, without the ring -/

variable {F : Type} {κ : ℕ} {G : Geo F κ} {ρ Z Ξ Ξ' β : ℝ} {X Y X' Y' : F → ℝ} {p q p' z : ℝ × ℝ} {i f : F} {k : ℕ} {v : Option F}

/-- `Z` is the greatest height of a follower at distance 3 or more from the middle column. -/
def Top (G : Geo F κ) (Z : ℝ) (X : F → ℝ) : Prop := (∀ f, 3 ≤ |G.u f| → X f ≤ Z) ∧ ∃ f, 3 ≤ |G.u f| ∧ X f = Z

/-- **All sound views are under the one height `Z`**, while the followers at distance 3 or more are high. -/
theorem snd_top (h : G.Snd X p v Ξ) (hi : ∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ X f) (hp : p.2 ≤ ρ) (hT : Top G Z X) : Ξ = Z := by
  obtain ⟨f, f3, hf⟩ := h.read hi (by linarith)
  obtain ⟨h1, g, -, hg⟩ := hT
  exact le_antisymm (hf ▸ h1 f f3) (hg ▸ h.le g)

/-- **All calls are under `Z`.** -/
theorem call_top (h : G.Call X Y' p i Ξ k) (hS : G.Snd X p (some i) Ξ') (hi : ∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ X f)
    (hp : p.2 ≤ ρ) (hT : Top G Z X) : Ξ = Z := by
  obtain ⟨le, ⟨f, -, f3, hf⟩, -⟩ := h.read hS hi (by linarith)
  obtain ⟨h1, g, -, hg⟩ := hT
  exact le_antisymm (hf ▸ h1 f f3) (hg ▸ le g)

/-- **The class of a follower under `Z`**: at `Z` (0), between `Z` and its right row (1), on this row (2), below it (3). -/
def cls (G : Geo F κ) (Z : ℝ) (X : F → ℝ) (f : F) : ℕ :=
  if Z ≤ X f then 0 else if G.ro Z f < X f then 1 else if G.ro Z f ≤ X f then 2 else 3

theorem ro_lt (f : F) : G.ro Z f < Z := by linarith [G.ro_le (Z := Z) f]

theorem cls_le : cls G Z X f ≤ 3 := by unfold cls; split_ifs <;> omega

/-- The class only goes up while the follower falls. -/
theorem cls_mono (h : X' f ≤ X f) : cls G Z X f ≤ cls G Z X' f := by
  unfold cls
  split_ifs <;> first | omega | (exfalso; linarith)

theorem cls_eq (h : X f ≤ Z) : (X f = Z ∧ cls G Z X f = 0) ∨ ((G.ro Z f < X f ∧ X f < Z) ∧ cls G Z X f = 1) ∨
    (X f = G.ro Z f ∧ cls G Z X f = 2) ∨ (X f < G.ro Z f ∧ cls G Z X f = 3) := by
  have r := ro_lt (G := G) (Z := Z) f
  rcases h.lt_or_eq with a | a
  · rcases lt_trichotomy (X f) (G.ro Z f) with b | b | b
    · refine .inr (.inr (.inr ⟨b, ?_⟩)); unfold cls
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    · refine .inr (.inr (.inl ⟨b, ?_⟩)); unfold cls
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left b.ge]
    · refine .inr (.inl ⟨⟨b, a⟩, ?_⟩); unfold cls
      rw [ite_eq_right (by linarith), ite_eq_left b]
  · exact .inl ⟨a, by unfold cls; rw [ite_eq_left a.ge]⟩

/-- **A good look lasts while no follower changes its class.** -/
theorem sees_fall (h : G.Sees X p z Z) (hX : ∀ f, X' f ≤ X f) (hc : ∀ f, cls G Z X' f = cls G Z X f) : G.Sees X' p z Z := by
  have hZ := h.snd.le
  have key : ∀ f, (X f = Z → X' f = Z) ∧ (X f = G.ro Z f → X' f = G.ro Z f) ∧ (X' f = G.ro Z f → X f = G.ro Z f) ∧
      (G.ro Z f < X f ∧ X f < Z → G.ro Z f < X' f ∧ X' f < Z) := fun f => by
    have r := ro_lt (G := G) (Z := Z) f
    have c := hc f
    rcases cls_eq (G := G) (hZ f) with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases cls_eq (G := G) ((hX f).trans (hZ f)) with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      first | (exfalso; omega) | exact ⟨fun _ => by linarith [b.1, a.1], fun _ => by linarith [b.1, a.1], fun _ => by linarith [b.1, a.1], fun _ => b⟩ |
        exact ⟨fun _ => b, fun _ => by linarith, fun _ => by linarith, fun h => by linarith [h.1, h.2]⟩ |
        exact ⟨fun _ => by linarith, fun _ => b, fun _ => a, fun h => by linarith [h.1, h.2]⟩ |
        exact ⟨fun _ => by linarith, fun _ => by linarith, fun _ => by linarith, fun h => by linarith [h.1, h.2]⟩
  obtain ⟨hV, f, s, s', hs, hs', r, r', d1, d2, d3⟩ := h
  refine ⟨fun g => ?_, f, s, s', hs, hs', r, r', fun h h' => d1 h ((key f).2.2.1 h'), fun h => (key f).2.1 (d2 h),
    fun h g hg => (key g).2.1 (d3 h g hg)⟩
  rcases hV g with a | a | ⟨a, a', a3⟩
  · exact .inl ((key g).1 a)
  · exact .inr (.inl ((key g).2.1 a))
  · obtain ⟨b, b'⟩ := (key g).2.2.2 ⟨a, a'⟩
    exact .inr (.inr ⟨b, b', a3⟩)

/-- **A good look lasts while the leader is on its way to the new target.** -/
theorem sees_go (h : G.Sees X p z Z) (hM : Mix p z p' β) (b0 : 0 ≤ β) (b1 : β ≤ 1) : G.Sees X p' z Z := by
  obtain ⟨hV, f, s, s', hs, hs', r, r', d1, d2, d3⟩ := h
  have rf := G.rank f
  have r1 : G.Ray p' Z f (G.r f) (s + β * (s' - s)) := ⟨by rw [hM.1, r.1, r'.1]; ring, by rw [hM.2, r.2, r'.2]; ring⟩
  refine ⟨fun g => ?_, f, s + β * (s' - s), s', ⟨mix_low b0 b1 hs.1 hs'.1, mix_high b0 b1 hs.2 hs'.2⟩, hs', r1, r',
    fun h => d1 ?_, fun h => d2 ?_, fun h => d3 ?_⟩
  · rcases hV g with a | a | ⟨a, a', a3⟩
    · exact .inl a
    · exact .inr (.inl a)
    · obtain ⟨e1, rfl, -⟩ := a3.inj r (G.rank g).1 (G.rank g).2 rf.1 rf.2 one_pos hs.1
      have e2 : s' = 1 := by
        rcases hs'.2.lt_or_eq with c | c
        · exact absurd (d2 (by linarith)) a.ne'
        · exact c
      refine .inr (.inr ⟨a, a', ?_⟩)
      rw [← e1, e2] at r1
      convert r1 using 1; ring
  · by_contra c; push Not at c
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c)]
  · by_contra c; push Not at c
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c)]
  · by_contra c; push Not at c
    have e1 := le_antisymm c.1 hs.1
    have e2 := le_antisymm c.2 hs'.1
    rw [e1, e2] at h; norm_num at h

/-- A call while the leader has a good look leaves no old target. -/
theorem tidy_called (h : G.Sees X p q Z) (hC : G.Call X Y' p i Z k) : Tidy G Z X Y' p q i := by
  obtain ⟨-, f, s, s', hs, hs', r, r', -, d2, -⟩ := h
  obtain ⟨r1, r2⟩ := hC.rank
  obtain ⟨rfl, rfl, rfl⟩ := hC.sig.inj r r1 r2 (G.rank f).1 (G.rank f).2 one_pos hs.1
  rcases hs'.2.lt_or_eq with c | rfl
  · exact .inl (le_antisymm hC.tgt.2 ((d2 c).le.trans hC.tgt.1))
  · exact .inr ⟨r, r', hC.tgt.1⟩

/-- A leader at `(0, Z)` with all followers at `Z` has a good look. -/
theorem sees_home (hX : ∀ f, X f = Z) (hp : p.1 = 0) (hp2 : p.2 = Z) : G.Sees X p p Z := by
  obtain ⟨g, -, -⟩ := G.ex 1 (.inl rfl) 1 (.inl rfl)
  have r : G.Ray p Z g (G.r g) 0 := ⟨by rw [hp]; ring, by rw [hp2]; ring⟩
  exact ⟨fun f => .inl (hX f), g, 0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, r, r, fun h => absurd h (lt_irrefl _),
    fun h => absurd h (lt_irrefl _), fun h => absurd h (by simp)⟩

variable [Fintype F]

/-- The followers at distance at most 2 from the middle column. -/
def near (G : Geo F κ) : Finset F := Finset.univ.filter fun f => |G.u f| = 1 ∨ |G.u f| = 2

theorem near_card : (near G).card ≤ 4 := by
  have h := Finset.card_le_card_of_injOn (s := near G) (t := ({1, -1} : Finset ℝ) ×ˢ ({1, 2} : Finset ℝ)) (fun f => (G.sg f, |G.u f|))
    (fun f hf => by
      have hf := (Finset.mem_filter.1 hf).2
      have hs := G.side f
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hs, hf⟩)
    (fun f _ g _ h => G.inj f g (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine h.trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two

/-- **The number of class changes** so far. -/
def change (G : Geo F κ) (Z : ℝ) (X : F → ℝ) : ℕ := ∑ f ∈ near G, cls G Z X f

/-- **At most 12 class changes** are possible. -/
theorem change_le : change G Z X ≤ 12 :=
  (Finset.sum_le_card_nsmul _ _ 3 fun _ _ => cls_le).trans (by rw [smul_eq_mul]; have := near_card (G := G); omega)

theorem change_mono (h : ∀ f, X' f ≤ X f) : change G Z X ≤ change G Z X' := Finset.sum_le_sum fun f _ => cls_mono (h f)

theorem change_same (h : ∀ f, X' f ≤ X f) (h3 : ∀ f, 3 ≤ |G.u f| → X' f = X f) (he : change G Z X' ≤ change G Z X) (f : F) :
    cls G Z X' f = cls G Z X f := by
  by_cases hf : f ∈ near G
  · exact ((Finset.sum_eq_sum_iff_of_le fun f _ => cls_mono (h f)).1 (le_antisymm (change_mono h) he) f hf).symm
  · have : 3 ≤ |G.u f| := by
      rcases G.cols f with a | a | a
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl a⟩) hf
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr a⟩) hf
      · exact a
    unfold cls; rw [h3 f this]

end abstract

open Settle (Cells same_lead same_inner inner_at inner_or lead_one lead_ex lead_iff inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd)
open SevenRow (Mode Close offs_mid abs_mix side_mix toward_side)
open SevenRowRest (leader_breaks image_places mode_step mode_mono)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View view_lead Lit)
open Six.Service (InOrder)

section units

/-! ## What one look of the leader does, wherever it is -/

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l : Fin n} {col : Fin n → Fin m} {ρ Z Ξ q σ β : ℝ}

/-- **The destinations of a leader in a break**, also from the middle column; `W` is the least height of a follower. -/
theorem break_any {i : Fin n} {Q : GridView m} {s : ℝ × ℝ} (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hW : ¬ ∃ h, WaitX x h)
    (hσ : σ = 1 ∨ σ = -1) (hQ : Sight (lower (x i).2 x) col i Q) (hs : BreakMove σ n (palette col).card Q 0 (x i).1 s) (hi : Leads x 0 i) :
    ∃ W, (∃ f, Inner n (x f).1 ∧ (x f).2 = W) ∧ (∀ f, Inner n (x f).1 → W ≤ (x f).2) ∧
      ((|(x i).1| ≤ 2 / 5 ∧ W + 1 / 10 < (x i).2 ∧ ∃ T, 0 ≤ (x i).1 * T ∧ |T| = 1 / 2 ∧ s = (T, 0)) ∨
       ((x i).2 + 2 * ((palette col).card : ℝ) + 2 ≤ W ∧ ∃ T, 0 ≤ (x i).1 * T ∧ |T| = 2 / 5 ∧ s = (T, 0)) ∨
       (|(x i).1| ≠ 2 / 5 ∧ W < (x i).2 + 2 * ((palette col).card : ℝ) + 2 ∧
         s = ((x i).1, W - 2 * ((palette col).card : ℝ) - 2 - (x i).2))) := by
  by_cases hu : (x i).1 = 0
  swap
  · exact SevenRow.break_dest ho hn hc hu hW hQ hs hi
  obtain ⟨w, ⟨⟨p, hp, hf, hw⟩, hmin⟩, hB⟩ := hs
  obtain ⟨h1, h2⟩ := tidy_inner hn hp hf
  obtain ⟨j, -, rfl⟩ := (hQ p).1 h1
  have hw : (x j).2 - (x i).2 = w := hw
  have low : ∀ f, Inner n (x f).1 → w + (x i).2 ≤ (x f).2 := fun f hf => by
    have := hmin _ (SevenColumnFirst.tidy_mem ho hQ hf ((inner_ne ho hn hc hi).1 hf)) (SevenSideEnds.foll_of hf)
    have : w ≤ (x f).2 - (x i).2 := this
    linarith
  refine ⟨w + (x i).2, ⟨j, h2, by linarith⟩, low, ?_⟩
  have e0 : outward σ 0 (x i).1 = σ := by unfold outward; rw [ite_eq_left rfl, ite_eq_left hu]
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  unfold BreakAt at hB
  rw [offs_mid, e0] at hB
  rcases hB with ⟨h0, -⟩ | ⟨-, ⟨h3, rfl⟩ | ⟨h5, ⟨h4, rfl⟩ | ⟨-, rfl⟩⟩⟩
  · rw [hu, abs_zero] at h0; norm_num at h0
  · exact .inr (.inl ⟨by linarith, 0 + σ * (2 / 5), by rw [hu, zero_mul], by rw [zero_add, abs_mul, hσ1]; norm_num, rfl⟩)
  · exact .inl ⟨h4.1.le, by linarith [h4.2], 0 + σ / 2, by rw [hu, zero_mul], by rw [zero_add, abs_div, hσ1]; norm_num, rfl⟩
  · exact .inr (.inr ⟨by rw [hu, abs_zero]; norm_num, by linarith [not_le.1 h5], Prod.ext rfl (by show w - _ - _ = _; ring)⟩)

/-- **A look of the leader in a break**: from `p` to the new target `z`; `W` is the least height of a follower. -/
def Brk (κ : ℕ) (q W : ℝ) (p z : ℝ × ℝ) : Prop :=
  (|p.1| ≤ 2 / 5 ∧ W + 1 / 10 < p.2 ∧ z.2 = p.2 ∧ 0 ≤ p.1 * z.1 ∧ |p.1| ≤ |z.1| ∧ 1 / 2 - |z.1| ≤ max 0 (1 / 2 - |p.1| - q)) ∨
  (p.2 + 2 * κ + 2 ≤ W ∧ z.2 = p.2 ∧ 0 ≤ p.1 * z.1 ∧
    ((|p.1| ≤ |z.1| ∧ |z.1| ≤ 2 / 5 ∧ 2 / 5 - |z.1| ≤ max 0 (2 / 5 - |p.1| - q)) ∨ (2 / 5 ≤ |z.1| ∧ |z.1| ≤ |p.1|))) ∨
  (|p.1| ≠ 2 / 5 ∧ W < p.2 + 2 * κ + 2 ∧ z.1 = p.1 ∧ W - 2 * κ - 2 ≤ z.2 ∧ z.2 ≤ p.2 ∧
    z.2 - (W - 2 * κ - 2) ≤ max 0 (p.2 - (W - 2 * κ - 2) - q))

/-- **A look of the leader without a good view.** -/
theorem look_break (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q)
    (hσ : σ = 1 ∨ σ = -1) {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hst : GridStep σ n (palette col) Q (x l).1 s) (hT : SevenOver.Toward q (x l) (y' l) s) (hno : ¬ SevenSideEnds.Views col x l) :
    SevenColumnHeight.Breaks (hts l x) (x l) (y' l) ∧
    ∃ W, (∃ f : Team' l, hts l x f = W) ∧ (∀ f, W ≤ hts l x f) ∧ Brk (palette col).card q W (x l) (y' l) := by
  have hb := leader_breaks ho hW hQ hst hl (fun h => hno (.inl h)) fun h => hno (.inr h)
  refine ⟨lead_breaks ho hn hc hW hQ hb hl hT, ?_⟩
  obtain ⟨W, ⟨f, hf, e1⟩, hmin, hd⟩ := break_any ho hn hc hW hσ hQ hb hl
  refine ⟨W, ⟨⟨f, (inner_ne ho hn hc hl).1 hf⟩, e1⟩, fun f => hmin f.1 ((inner_ne ho hn hc hl).2 f.2), ?_⟩
  rcases hd with ⟨d, d1, S, t1, t3, rfl⟩ | ⟨d, S, t1, t3, rfl⟩ | ⟨d, d1, rfl⟩
  · obtain ⟨g1, g2, g3, -⟩ := toward_side hq hT t1 t3
    obtain ⟨g3, -, g5⟩ := g3 (by linarith)
    exact .inl ⟨d, d1, g1, g2, g3, g5⟩
  · obtain ⟨g1, g2, g3, g4⟩ := toward_side hq hT t1 t3
    refine .inr (.inl ⟨d, g1, g2, ?_⟩)
    rcases le_total |(x l).1| (2 / 5) with k | k
    · exact .inl (g3 k)
    · exact .inr ⟨(g4 k).1, (g4 k).2.1⟩
  · obtain ⟨g1, g2, g3, g4⟩ := hT.vert hq (by linarith)
    exact .inr (.inr ⟨d, d1, g1, g2, g3, g4⟩)

/-- The move of a break is one of the moves of `Mode`; it is not deeper than `3 κ + 13/5` below the row. -/
theorem Brk.mode {κ : ℕ} {W : ℝ} {p z : ℝ × ℝ} {f : Fin n} (h : Brk κ q W p z) (hf : Inner n (x f).1) (e1 : (x f).2 = W) (hWρ : W ≤ ρ) :
    Mode κ x ρ p z := by
  rcases h with ⟨-, a, b, d, d', -⟩ | ⟨a, b, d, h⟩ | ⟨a, -, b, -, d, -⟩
  · exact .inr (.inl ⟨b, d, d', f, hf, by linarith⟩)
  · exact .inr (.inr ⟨b, by linarith, d, h.imp (fun h => ⟨h.1, h.2.1⟩) id⟩)
  · exact .inl ⟨b, a, d⟩

theorem Brk.deep {κ : ℕ} {W : ℝ} {p z : ℝ × ℝ} (h : Brk κ q W p z) (hWρ : ρ - κ - 3 / 5 ≤ W) (hp : ρ - 3 * κ - 13 / 5 ≤ p.2) :
    ρ - 3 * κ - 13 / 5 ≤ z.2 := by
  rcases h with ⟨-, -, b, -⟩ | ⟨-, b, -⟩ | ⟨-, -, -, b, -⟩ <;> linarith

/-- **A look of the leader in a homecoming.** -/
theorem look_home (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h)
    {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hst : GridStep σ n (palette col) Q (x l).1 s) (hT : SevenOver.Toward q (x l) (y' l) s) (hH : ∃ H, HomeAt n (Finset.univ.image x) H) :
    ∃ H β, (∀ f, hts l x f = H) ∧ (x l).1 ≠ 0 ∧ |(x l).1| < 2 / 5 ∧ (x l).2 = H + |(x l).1| / 4 ∧ (0 ≤ β ∧ β ≤ 1) ∧
      y' l = partWay (x l) (0, H) β ∧ (β = 1 ∨ q ^ 2 ≤ Six.Service.sqDist (x l) (y' l)) := by
  have hv := view_pts hQ
  obtain ⟨H₀, hH₀⟩ := hH
  have hH₁ := (homeAt_iff (image_places x)).1 hH₀
  rcases hst with ⟨-, H, hh, ⟨hi, -⟩ | ⟨-, b, hb, -, rfl⟩⟩ | ⟨hno, -⟩
  · exact absurd hl.2 (hi 0 hl.1)
  · obtain rfl := (base_odd ho).1 hb
    obtain ⟨a1, a2, b, l', hl', hne⟩ := (homeAt_iff hv).1 hh
    obtain rfl := (base_odd ho).1 hl'.1
    obtain rfl := lead_one hn hc hl' hl
    obtain ⟨⟨a3, a4⟩, a5⟩ := a2 0 l' hl
    rw [offs_mid] at a3 a4 a5
    obtain ⟨β, b0, b1, hz, hd⟩ := hT
    refine ⟨H + (x l').2, β, fun f => a1 f.1 ((inner_ne ho hn hc hl).2 f.2), hne, lt_of_le_of_ne a4 fun h5 => hW ?_, a5, ⟨b0, b1⟩, hz, hd⟩
    refine ⟨(x l').2, fun b l'' hl'' => ?_, fun f hf => ?_⟩
    · obtain rfl := (base_odd ho).1 hl''.1
      rw [lead_one hn hc hl'' hl, offs_mid]; exact ⟨h5, rfl⟩
    · rw [a1 f hf]; linarith
  · exact absurd ⟨H₀ + 0 - (x l).2, (homeAt_iff hv).2 (by rwa [sub_add_cancel])⟩ hno

/-- **A look of the leader**, in general. -/
theorem look_any (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x) (hq : 0 ≤ q)
    (hσ : σ = 1 ∨ σ = -1) {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hst : GridStep σ n (palette col) Q (x l).1 s) (hT : SevenOver.Toward q (x l) (y' l) s) :
    (∃ H β, (∀ f, hts l x f = H) ∧ (x l).1 ≠ 0 ∧ |(x l).1| < 2 / 5 ∧ (x l).2 = H + |(x l).1| / 4 ∧ (0 ≤ β ∧ β ≤ 1) ∧
      y' l = partWay (x l) (0, H) β ∧ (β = 1 ∨ q ^ 2 ≤ Six.Service.sqDist (x l) (y' l))) ∨
    (∃ Ξ, (geo ho hn col hle).Sees (hts l x) (x l) (y' l) Ξ) ∨
    (SevenColumnHeight.Breaks (hts l x) (x l) (y' l) ∧
      ∃ W, (∃ f : Team' l, hts l x f = W) ∧ (∀ f, W ≤ hts l x f) ∧ Brk (palette col).card q W (x l) (y' l)) := by
  by_cases hH : ∃ H, HomeAt n (Finset.univ.image x) H
  · exact .inl (look_home ho (by omega) hc hl hW hQ hst hT hH)
  · by_cases hS : ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then a else col j))
    · obtain ⟨c, hcK, hS⟩ := hS
      exact .inr (.inl (lead_sees ho hn hle hc h2 htw hl hF hcK hS hQ hst hT))
    · exact .inr (.inr (look_break ho (by omega) hc hl hW hq hσ hQ hst hT fun h => h.elim hH hS))

/-- **A look of a leader that fits** is a good look. -/
theorem look_fit (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hF : ¬ FinX col x)
    {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hst : GridStep σ n (palette col) Q (x l).1 s) (hT : SevenOver.Toward q (x l) (y' l) s)
    (h : (geo ho hn col hle).Fit (hts l x) (x l) Z) : ∃ Ξ, (geo ho hn col hle).Sees (hts l x) (x l) (y' l) Ξ := by
  obtain ⟨hN, hI⟩ := order_fit ho hn hle hc h2 htw hl h
  have := Six.Service.inOrder_sound (SevenSideEnds.team_near (by omega) ho hc h2 htw hl hN) hI
  have e1 : (fun j => (x j, if j = l then col l else col j)) = fun j => (x j, col j) := funext fun j => by
    split_ifs with h
    · rw [h]
    · rfl
  rw [← e1] at this
  exact lead_sees ho hn hle hc h2 htw hl hF (mem_palette col l) this hQ hst hT

/-- **Out of reach**: place and target of the leader are below all signal points, or `2/5` or more off the middle column on one side. -/
def Dark (ρ : ℝ) (p q : ℝ × ℝ) : Prop :=
  (p.2 < ρ - 9 / 20 ∧ q.2 < ρ - 9 / 20) ∨ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ 2 / 5 ≤ t * p.1 ∧ 2 / 5 ≤ t * q.1

theorem Dark.go {p q p' : ℝ × ℝ} (h : Dark ρ p q) (hM : Mix p q p' β) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Dark ρ p' q := by
  rcases h with ⟨a, b⟩ | ⟨t, ht, a, b⟩
  · refine .inl ⟨?_, b⟩
    rw [hM.2]
    rcases b1.lt_or_eq with c | rfl
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 b.le), mul_pos (sub_pos.2 c) (sub_pos.2 a)]
    · linarith
  · exact .inr ⟨t, ht, hM.low b0 b1 a b, b⟩

theorem Dark.brk {p z : ℝ × ℝ} {F : Type} {X : F → ℝ} (h : Dark ρ p p) (hB : SevenColumnHeight.Breaks X p z) : Dark ρ p z := by
  rcases h with ⟨a, -⟩ | ⟨t, ht, a, -⟩
  · exact .inl ⟨a, hB.le.trans_lt a⟩
  · exact .inr ⟨t, ht, a, hB.keep ht (by norm_num) le_rfl a⟩

/-- A sound view, or a homecoming, has the leader within reach. -/
theorem dark_dark (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h)
    (hF : ¬ FinX col x) (hi : ∀ f, 3 ≤ |(geo ho hn col hle).u f| → ρ - 1 / 10 ≤ hts l x f) {y₀ : ℝ × ℝ}
    (hD : Dark ρ (x l) y₀) : (¬ ∃ H, HomeX x H) ∧ ∀ i w S, View col x i w S → ¬ Sound n (palette col) S := by
  have h5 : 5 ≤ n := by omega
  constructor
  · rintro ⟨H, h1, h2, -⟩
    obtain ⟨⟨c3, c4⟩, c5⟩ := h2 0 l hl
    rw [offs_mid] at c3 c4 c5
    rcases hD with ⟨a, -⟩ | ⟨t, ht, a, -⟩
    · obtain ⟨f, -, hf⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 3 (.inr (.inr rfl))
      have := hi f hf.ge
      have e1 : hts l x f = H := h1 f.1 ((inner_ne ho h5 hc hl).2 f.2)
      linarith
    · rw [← abs_side ht (by linarith)] at a
      have h5' : |(x l).1| = 2 / 5 := le_antisymm c4 a
      refine hW ⟨(x l).2, fun b' l' hl' => ?_, fun f hf => ?_⟩
      · obtain rfl := (base_odd ho).1 hl'.1
        rw [lead_one h5 hc hl' hl, offs_mid]; exact ⟨h5', rfl⟩
      · rw [h1 f hf, c5, h5']; linarith
  · intro i w S hV hS
    obtain ⟨v, hv⟩ : ∃ v : Option (Team' l), ∀ f : Team' l, some f ≠ v → f.1 ≠ i := by
      by_cases h : i = l
      · exact ⟨none, fun f _ => by rw [h]; exact f.2⟩
      · exact ⟨some ⟨i, h⟩, fun f hf he => hf (congrArg some (Subtype.ext he))⟩
    obtain ⟨-, Ξ, h⟩ := sound_snd ho hn hle hc hl hF hV hS hv
    obtain ⟨b1, b2, b3⟩ := h.box
    rcases hD with ⟨a, -⟩ | ⟨t, ht, a, -⟩
    · obtain ⟨f, f3, hf⟩ := h.read hi (by linarith)
      have := hi f f3
      have hf : hts l x f = Ξ := hf
      linarith
    · rw [← abs_side ht (by linarith)] at a; linarith

theorem dark_lit (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h)
    (hF : ¬ FinX col x) (hi : ∀ f, 3 ≤ |(geo ho hn col hle).u f| → ρ - 1 / 10 ≤ hts l x f) {y₀ : ℝ × ℝ}
    (hD : Dark ρ (x l) y₀) : (∀ i, ¬ Lit col x i) ∧ ¬ SevenSideEnds.Views col x l := by
  obtain ⟨a, b⟩ := dark_dark ho hn hle hc hl hW hF hi hD
  refine ⟨fun i => ?_, ?_⟩
  · rintro (h | ⟨S, h1, h3⟩)
    · exact a h
    · exact b i _ S h1 h3
  · rintro (⟨H, h⟩ | ⟨c, hcK, hS⟩)
    · exact a ⟨_, (homeAt_iff (image_places x)).1 h⟩
    · exact b l 0 _ (view_lead x l hcK) hS

/-! ## The state of the leader at all times -/

/-- The leader is not above the row and not too deep; it is within `2/5`, target included, or its move is a move of a break. -/
structure LeadOk (κ : ℕ) (ρ : ℝ) (x : Fin n → ℝ × ℝ) (p q : ℝ × ℝ) : Prop where
  top : p.2 ≤ ρ ∧ q.2 ≤ ρ
  deep : ρ - 3 * κ - 13 / 5 ≤ p.2 ∧ ρ - 3 * κ - 13 / 5 ≤ q.2
  mode : (|p.1| < 2 / 5 ∧ |q.1| < 2 / 5) ∨ Mode κ x ρ p q

/-- A move keeps the kind of the move, also on the middle column. -/
theorem mode_go {κ : ℕ} {a z p : ℝ × ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hp : p = partWay a z β) (hM : Mode κ x ρ a z) : Mode κ x ρ p z := by
  by_cases ha : a.1 = 0
  swap
  · exact (mode_step b0 b1 hp ha hM).1
  have e1 : p.1 = β * z.1 := by rw [hp, part_fst, ha]; ring
  have e2 : p.2 = a.2 + β * (z.2 - a.2) := by rw [hp, part_snd]
  have s1 : 0 ≤ p.1 * z.1 := by rw [e1]; nlinarith [mul_nonneg b0 (mul_self_nonneg z.1)]
  have s2 : |p.1| ≤ |z.1| := by rw [e1, abs_mul, abs_of_nonneg b0]; exact mul_le_of_le_one_left (abs_nonneg _) b1
  rcases hM with ⟨c, c1, c2⟩ | ⟨c, -, -, f, hf, c3⟩ | ⟨c, c1, -, c3⟩
  · have e3 : p.1 = 0 := by rw [e1, c, ha, mul_zero]
    refine .inl ⟨by rw [e3, c, ha], by rw [e3, abs_zero]; norm_num, by rw [e2]; exact mix_low b0 b1 c2 le_rfl⟩
  · have e3 : p.2 = a.2 := by rw [e2, c]; ring
    exact .inr (.inl ⟨by rw [e3, c], s1, s2, f, hf, by rw [e3]; exact c3⟩)
  · have e3 : p.2 = a.2 := by rw [e2, c]; ring
    refine .inr (.inr ⟨by rw [e3, c], by rw [e3]; exact c1, s1, .inl ⟨s2, ?_⟩⟩)
    rcases c3 with ⟨-, c3⟩ | ⟨c3, c4⟩
    · exact c3
    · rw [ha, abs_zero] at c4; linarith [abs_nonneg z.1]

theorem LeadOk.go {κ : ℕ} {p q p' : ℝ × ℝ} (h : LeadOk κ ρ x p q) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hp : p' = partWay p q β) : LeadOk κ ρ x p' q := by
  have e1 : p'.1 = p.1 + β * (q.1 - p.1) := by rw [hp]; rfl
  have e2 : p'.2 = p.2 + β * (q.2 - p.2) := by rw [hp]; rfl
  refine ⟨⟨by rw [e2]; exact mix_high b0 b1 h.top.1 h.top.2, h.top.2⟩, ⟨by rw [e2]; exact mix_low b0 b1 h.deep.1 h.deep.2, h.deep.2⟩, ?_⟩
  rcases h.mode with ⟨a, b⟩ | h
  · refine .inl ⟨lt_of_le_of_lt (b := max |p.1| |q.1|) ?_ (max_lt a b), b⟩
    rw [e1, abs_le]
    constructor
    · exact mix_low b0 b1 (by linarith [neg_abs_le p.1, le_max_left |p.1| |q.1|]) (by linarith [neg_abs_le q.1, le_max_right |p.1| |q.1|])
    · exact mix_high b0 b1 ((le_abs_self _).trans (le_max_left _ _)) ((le_abs_self _).trans (le_max_right _ _))
  · exact .inr (mode_go b0 b1 hp h)

theorem LeadOk.fall {κ : ℕ} {p q : ℝ × ℝ} (h : LeadOk κ ρ x p q) (hx : ∀ f, Inner n (x f).1 → Inner n (x' f).1 ∧ (x' f).2 ≤ (x f).2) :
    LeadOk κ ρ x' p q := ⟨h.top, h.deep, h.mode.imp id fun h => mode_mono h fun f hf _ => hx f hf⟩

/-- **A look of the leader keeps this.** -/
theorem LeadOk.look (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x) (hq : 0 ≤ q)
    (hσ : σ = 1 ∨ σ = -1) {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hst : GridStep σ n (palette col) Q (x l).1 s) (hT : SevenOver.Toward q (x l) (y' l) s)
    (hi : ∀ f, 3 ≤ |(geo ho hn col hle).u f| → ρ - 1 / 10 ≤ hts l x f)
    (hX : ∀ f, ρ - (palette col).card - 3 / 5 ≤ hts l x f ∧ hts l x f ≤ ρ) {y₀ : ℝ × ℝ} (h : LeadOk (palette col).card ρ x (x l) y₀) :
    LeadOk (palette col).card ρ x (x l) (y' l) := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨g, -, -⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 1 (.inl rfl)
  rcases look_any ho hn hle hc h2 htw hl hW hF hq hσ hQ hst hT with ⟨H, β, a1, a2, a3, a4, ⟨b0, b1⟩, a5, -⟩ | ⟨Ξ, hS⟩ | ⟨-, W, ⟨f, e1⟩, hmin, hB⟩
  · have hg := hX g
    rw [a1 g] at hg
    have e1 : (y' l).1 = (x l).1 + β * (0 - (x l).1) := by rw [a5]; rfl
    have e2 : (y' l).2 = (x l).2 + β * (H - (x l).2) := by rw [a5]; rfl
    refine ⟨⟨h.top.1, by rw [e2]; exact mix_high b0 b1 h.top.1 hg.2⟩, ⟨h.deep.1, by rw [e2]; exact mix_low b0 b1 h.deep.1 (by linarith)⟩,
      .inl ⟨a3, ?_⟩⟩
    have e3 : (y' l).1 = (1 - β) * (x l).1 := by rw [e1]; ring
    rw [e3, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt a3
  · obtain ⟨-, f, s, s', hs, hs', r, r', -, -, -⟩ := id hS
    have rf := (geo ho hn col hle).rank f
    obtain ⟨c1, c2, -, c3⟩ := r.box rf.1 rf.2 hs.1 hs.2
    obtain ⟨d1, d2, -, d3⟩ := r'.box rf.1 rf.2 hs'.1 hs'.2
    obtain ⟨g', g3, hg'⟩ := hS.snd.read hi (by linarith [h.top.1])
    have b1 := hi g' g3
    have b2 := (hX g').2
    rw [hg'] at b1 b2
    exact ⟨⟨h.top.1, by linarith⟩, ⟨h.deep.1, by linarith⟩, .inl ⟨by linarith, by linarith⟩⟩
  · have e1' : (x f.1).2 = W := e1
    have hf := hX f
    rw [e1] at hf
    have hin := (inner_ne ho (by omega) hc hl).2 f.2
    have M := hB.mode hin e1' hf.2
    exact ⟨⟨h.top.1, (SevenRow.mode_le M).trans h.top.1⟩, ⟨h.deep.1, hB.deep hf.1 h.deep.1⟩, .inr M⟩

/-- A complete break is settled, near the row. -/
theorem LeadOk.settled (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h : LeadOk (palette col).card ρ x (x l) (y l))
    (hf : ∀ f, Inner n (x f).1 → ρ - (palette col).card - 3 / 5 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ ρ) (hW : ∃ h, WaitX x h) :
    Settled x y ∧ SevenColumnFixed.Down (palette col).card x y ρ l := by
  obtain ⟨k, h1, -⟩ := id hW
  have a := (h1 0 l hl).1
  rw [offs_mid] at a
  have hD : SevenColumnFixed.Down (palette col).card x y ρ l := ⟨hl, fun h0 => by rw [h0, abs_zero] at a; norm_num at a, h.top.1, h.deep,
    h.mode.resolve_left fun h => by linarith [h.1], hf⟩
  exact ⟨hD.settled ho hn hc hW, hD⟩

end units

section runs

open SevenOver (epochs_falls completes_aims part_le_max unit_event)
open SevenRowRest (cells_run Dropped)
open SevenCalledEnds (Eye)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Z β : ℝ} {s t a b T N : ℕ}

/-! ## One event of a run -/

/-- One event: nothing, a move, or a look, with the sign of the coordinate system. -/
theorem event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt t) (aimAt r t)) :
    (placesAt r α c (t + 1) = placesAt r α c t ∧ aimsAt r α c (t + 1) = aimsAt r α c t) ∨
      (∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β ∧
        (∀ j, j ≠ i → placesAt r α c (t + 1) j = placesAt r α c t j) ∧ aimsAt r α c (t + 1) = aimsAt r α c t) ∨ ∃ i, Eye r α c t i := by
  have hE := (run_event hr (t := t) fun _ _ e => hFr.inj hn (congrArg (fun q : P => q 0) e)).1
  have hU := (unit_event hδ hr hn h2 hFr).2.1
  have aims : aimAt r (t + 1) = aimAt r t → aimsAt r α c (t + 1) = aimsAt r α c t := fun h => by unfold aimsAt; rw [h]
  rcases hE with ⟨-, h⟩ | ⟨-, -, -, -, h⟩ | ⟨i, h⟩
  · rcases hU with h' | h' | ⟨i, hi⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inl ⟨hi.1, aims h⟩
  · rcases hU with h' | h' | ⟨i, hi⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inl ⟨hi.1, aims h⟩
  · exact .inr (.inr ⟨i, SevenCalledEnds.eye_of hδ hn h2 hFr h⟩)

/-- What one event does to one robot. -/
theorem robot_eye (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (i : Fin w.1.n) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β ∧
      aimsAt r α c (t + 1) i = aimsAt r α c t i) ∨ Eye r α c t i := by
  have same : placesAt r α c (t + 1) i = placesAt r α c t i → aimsAt r α c (t + 1) i = aimsAt r α c t i →
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β ∧
        aimsAt r α c (t + 1) i = aimsAt r α c t i := fun h1 h3 =>
    ⟨0, le_rfl, zero_le_one, by rw [h1]; unfold partWay; simp, h3⟩
  rcases event hδ hr hn h2 hFr with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, hl⟩
  · exact .inl (same (by rw [h1]) (by rw [h3]))
  · by_cases hi : i = j
    · subst hi; exact .inl ⟨β, b0, b1, hj, by rw [h3]⟩
    · exact .inl (same (hne i hi) (by rw [h3]))
  · by_cases hi : i = j
    · subst hi; exact .inr hl
    · exact .inl (same (by rw [hl.1]) (hl.2.2.1 i hi))

/-- **In each epoch a robot arrives at the target that it had at the beginning.** -/
theorem arrive (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : ∀ t ≥ a, Framed α c (r.posAt t) (aimAt r t)) (i : Fin w.1.n) (hT : r.EpochsBetween 1 a b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ placesAt r α c t i = aimsAt r α c a i ∧ aimsAt r α c t i = aimsAt r α c a i := by
  obtain ⟨u, hu, hub⟩ := hT
  have hub : u ≤ b := hub
  obtain ⟨v₀, v, a1, a2, a3, -, a5⟩ := hu.2 i
  by_contra hno
  push Not at hno
  have key : ∀ t ≥ a, t ≤ v → aimsAt r α c t i = aimsAt r α c a i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ t ht ih =>
      intro hv
      have i1 := ih (by omega)
      rcases robot_eye hδ hr hn h2 (hFr t ht) i with ⟨-, -, -, -, h⟩ | h
      · rw [h, i1]
      · exact absurd i1 (hno t ht (by omega) (h.2.1.symm.trans i1))
  have hv := key v (a1.trans a2) le_rfl
  have hp := completes_aims (α := α) (c := c) a5
  rcases robot_eye hδ hr hn h2 (hFr v (a1.trans a2)) i with ⟨-, -, -, -, h⟩ | h
  · exact hno (v + 1) (by omega) (by omega) (hp.trans hv) (h.trans hv)
  · exact hno v (a1.trans a2) (by omega) (h.2.1.symm.trans hv) hv

/-! ## The first phase without a call of a follower at distance 3 or more -/

/-- **What holds from a dropped row on**, from `s` to `T`, while the start is not over, no view of the final phase occurs and no follower at
distance 3 or more is called. -/
structure Phase (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n}
    {l : Fin w.1.n} (hle : ((e l : ℕ) : ℝ) = half w.1.n) (s T : ℕ) : Prop where
  fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t)
  cells : ∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l
  wait : ∀ t, s ≤ t → t ≤ T → ¬ ∃ h, WaitX (placesAt r α c t) h
  fine : ∀ t, s ≤ t → t ≤ T → ¬ SevenSideEnds.Done r α c ρ t ∧ ¬ FinX w.1.col (placesAt r α c t)
  lead : ∀ t, s ≤ t → t ≤ T → LeadOk (palette w.1.col).card ρ (placesAt r α c t) (placesAt r α c t l) (aimsAt r α c t l)
  foll : ∀ t, s ≤ t → t ≤ T → ∀ f, ρ - (palette w.1.col).card - 3 / 5 ≤ hts l (aimsAt r α c t) f ∧
    hts l (aimsAt r α c t) f ≤ hts l (placesAt r α c t) f ∧ hts l (placesAt r α c t) f ≤ ρ
  far : ∀ t, s ≤ t → t ≤ T → ∀ f, 3 ≤ |(geo ho hn w.1.col hle).u f| → ρ - 1 / 10 ≤ hts l (aimsAt r α c t) f ∧
    hts l (aimsAt r α c (t + 1)) f = hts l (aimsAt r α c t) f

theorem stage_foll {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l : Fin n} {col : Fin n → Fin m} (ho : Odd n) (hn : 7 ≤ n)
    (hle : ((e l : ℕ) : ℝ) = half n) (h : Stage ho hn col hle ρ Z x y) (f : Team' l) :
    ρ - (palette col).card - 3 / 5 ≤ hts l y f ∧ hts l y f ≤ hts l x f ∧ hts l x f ≤ ρ := by
  have key : ∀ {p q}, (geo ho hn col hle).Base ρ Z (hts l x) (hts l y) p q → hts l y f ≤ hts l x f ∧ hts l x f ≤ ρ :=
    fun h => ⟨h.yx f, (h.xZ f).trans h.high⟩
  rcases h with ⟨h, h', -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨h' f, key h⟩
  · exact ⟨h.floor f, key h.base⟩
  · exact ⟨h.floor f, key h.base⟩

/-- **No complete break occurs before the start is over**, and the data of `Phase` hold. -/
theorem phase_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) : ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n)
      (hle : ((e l : ℕ) : ℝ) = half w.1.n), ∀ T,
      (∀ t, s ≤ t → t ≤ T → ¬ SevenSideEnds.Done r α c ρ t ∧ ¬ FinX w.1.col (placesAt r α c t)) →
      (∀ t, s ≤ t → t < T → ¬ FarCall r α c ρ t) → Open r α c s (T + 1) ∧ (¬ FarCall r α c ρ T → Phase r α c ρ ho hn hle s T) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c s hFr
  obtain ⟨e, l, hle, h1, h3⟩ := run_stage hδ hr ho hn h2 hFr hD
  refine ⟨e, l, hle, fun T hno hfar => ?_⟩
  have inn : ∀ t ≥ s, ∀ f, Inner w.1.n (placesAt r α c t f).1 ↔ f ≠ l := fun t ht f => inner_ne ho h5 (h1 t ht).1 (h1 t ht).2.1
  have far : ∀ t, s ≤ t → ¬ FarCall r α c ρ t → ∀ f, 3 ≤ |(geo ho hn w.1.col hle).u f| → ρ - 1 / 10 ≤ hts l (aimsAt r α c t) f ∧
      hts l (aimsAt r α c (t + 1)) f = hts l (aimsAt r α c t) f := fun t ht hF f hf => by
    have hi := (inn t ht f.1).2 f.2
    have hu : 2 < |(placesAt r α c t f.1).1| := by
      rw [col_dist ho hn w.1.col hle (h1 t ht).1 hi f.2]; linarith
    constructor
    · by_contra h; exact hF ⟨f.1, hi, hu, .inl (not_le.1 h)⟩
    · by_contra h; exact hF ⟨f.1, hi, hu, .inr h⟩
  have foll : ∀ t, s ≤ t → Open r α c s t → ∀ f, ρ - (palette w.1.col).card - 3 / 5 ≤ hts l (aimsAt r α c t) f ∧
      hts l (aimsAt r α c t) f ≤ hts l (placesAt r α c t) f ∧ hts l (placesAt r α c t) f ≤ ρ := fun t ht hO f => by
    obtain ⟨Z, hZ⟩ := h3 t ht hO; exact stage_foll ho hn hle hZ f
  have wait : ∀ t, s ≤ t → t ≤ T → Open r α c s t → LeadOk (palette w.1.col).card ρ (placesAt r α c t) (placesAt r α c t l) (aimsAt r α c t l) →
      ¬ ∃ h, WaitX (placesAt r α c t) h := fun t ht htT hO hL hW => by
    obtain ⟨a, a'⟩ := hL.settled ho h5 (h1 t ht).1 (h1 t ht).2.1 (fun f hf => foll t ht hO ⟨f, (inn t ht f).1 hf⟩) hW
    exact (hno t ht htT).1 (done_of_settled ho h5 (h1 t ht).1 a a')
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have key : ∀ t, s ≤ t → t ≤ T → Open r α c s t ∧
      LeadOk (palette w.1.col).card ρ (placesAt r α c t) (placesAt r α c t l) (aimsAt r α c t l) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨a, a'⟩ := hD.2 l (h1 s le_rfl).2.1
      have a1 := (hD.1.1 l (h1 s le_rfl).2.1).1
      refine ⟨fun u h h' => absurd h' (by omega), ?_⟩
      rw [a]
      exact ⟨⟨a1.le, a1.le⟩, ⟨by linarith, by linarith⟩, .inl ⟨a', a'⟩⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨hO, hL⟩ := ih (by omega)
      obtain ⟨hc, hl, -⟩ := h1 t ht
      have hW := wait t ht (by omega) hO hL
      have hF := (hno t ht (by omega)).2
      refine ⟨fun u h h' => ?_, ?_⟩
      · rcases (Nat.lt_succ_iff.1 h').lt_or_eq with h' | rfl
        · exact hO u h h'
        · exact ⟨hW, hF⟩
      rcases event hδ hr h5 h2 (fr t ht) with ⟨k1, k3⟩ | ⟨i, β, b0, b1, hi, hne, k3⟩ | ⟨i, k1, k2, k3, Q, σ, z, hσ, hQ, hs, hTo⟩
      · rw [k1, k3]; exact hL
      · rw [k3]
        by_cases hil : i = l
        · subst hil
          refine (hL.go b0 b1 hi).fall fun f hf => ?_
          rw [hne f ((inn t ht f).1 hf)]; exact ⟨hf, le_rfl⟩
        · rw [hne l (Ne.symm hil)]
          refine hL.fall fun f hf => ⟨(inn (t + 1) (by omega) f).2 ((inn t ht f).1 hf), ?_⟩
          exact (SevenColumnFixed.move_foll (foll t ht hO ⟨f, (inn t ht f).1 hf⟩).2.1 b0 b1 hi hne).1
      · rw [k1]
        by_cases hil : i = l
        · subst hil
          have hf := far t ht (hfar t ht (by omega))
          have hX := foll t ht hO
          exact hL.look ho hn hle hc h2 w.2.2.2 hl hW hF hq hσ hQ hs hTo (fun f h => (hf f h).1.trans (hX f).2.1)
            fun f => ⟨(hX f).1.trans (hX f).2.1, (hX f).2.2⟩
        · rw [k3 l (Ne.symm hil)]; exact hL
  have op : s ≤ T → Open r α c s (T + 1) := fun hsT u h h' => by
    obtain ⟨a, a'⟩ := key u h (by omega)
    exact ⟨wait u h (by omega) a a', (hno u h (by omega)).2⟩
  refine ⟨fun u h h' => op (by omega) u h h', fun hFT => ⟨fr, fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.1⟩, fun t ht htT => ?_, hno, fun t ht htT => (key t ht htT).2,
    fun t ht htT => foll t ht (key t ht htT).1, fun t ht htT => far t ht ?_⟩⟩
  · exact (op (by omega) t ht (by omega)).1
  · rcases htT.lt_or_eq with h | rfl
    · exact hfar t ht h
    · exact hFT

namespace Phase

variable {ho : Odd w.1.n} {hn : 7 ≤ w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} {hle : ((e l : ℕ) : ℝ) = half w.1.n}

theorem sub (P : Phase r α c ρ ho hn hle s T) (h : t ≤ T) : Phase r α c ρ ho hn hle s t :=
  ⟨P.fr, P.cells, fun u h1 h3 => P.wait u h1 (h3.trans h), fun u h1 h3 => P.fine u h1 (h3.trans h), fun u h1 h3 => P.lead u h1 (h3.trans h),
    fun u h1 h3 => P.foll u h1 (h3.trans h), fun u h1 h3 => P.far u h1 (h3.trans h)⟩

theorem high (P : Phase r α c ρ ho hn hle s T) (h1 : s ≤ t) (h3 : t ≤ T) (f : Team' l) (hf : 3 ≤ |(geo ho hn w.1.col hle).u f|) :
    ρ - 1 / 10 ≤ hts l (placesAt r α c t) f := (P.far t h1 h3 f hf).1.trans (P.foll t h1 h3 f).2.1

/-- The followers only fall. -/
theorem fall (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ t) (h3 : t ≤ T) (f : Team' l) : hts l (placesAt r α c (t + 1)) f ≤ hts l (placesAt r α c t) f := by
  have a := (P.foll t h1 h3 f).2.1
  rcases robot_eye hδ hr (by omega) h2 (P.fr t h1) f.1 with ⟨β, b0, b1, k, -⟩ | k
  · show (placesAt r α c (t + 1) f.1).2 ≤ _
    rw [k, part_snd]; exact mix_high b0 b1 le_rfl a
  · unfold hts; rw [k.1]

theorem falls (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ a) (hab : a ≤ b) (h3 : b ≤ T) (f : Team' l) : hts l (placesAt r α c b) f ≤ hts l (placesAt r α c a) f := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (P.fall hδ hr h2 (by omega) (by omega) f).trans (ih (by omega))

/-! ### The leader out of reach -/

theorem dark_next (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ t) (h3 : t < T) (h : Dark ρ (placesAt r α c t l) (aimsAt r α c t l)) :
    Dark ρ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) := by
  obtain ⟨hc, hl⟩ := P.cells t h1
  rcases robot_eye hδ hr (by omega) h2 (P.fr t h1) l with ⟨β, b0, b1, k, k'⟩ | ⟨k1, k2, k3, Q, σ, z, hσ, hQ, hs, hTo⟩
  · rw [k']; exact h.go (β := β) ⟨by rw [k, part_fst], by rw [k, part_snd]⟩ b0 b1
  · have hW := P.wait t h1 h3.le
    have hF := (P.fine t h1 h3.le).2
    have hv := (dark_lit ho hn hle hc hl hW hF (P.high h1 h3.le) h).2
    rw [k1]; rw [k2] at h
    exact h.brk (look_break ho (by omega) hc hl hW (div_pos hδ (P.fr t h1).1).le hσ hQ hs hTo hv).1

theorem dark_on (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ a) (h : Dark ρ (placesAt r α c a l) (aimsAt r α c a l)) (hab : a ≤ b) (h3 : b ≤ T) :
    Dark ρ (placesAt r α c b l) (aimsAt r α c b l) := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hb ih => exact P.dark_next hδ hr h2 (by omega) (by omega) (ih (by omega))

/-- **A look of the leader out of reach is a look in a break.** -/
theorem dark_look (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (h1 : s ≤ t) (h3 : t ≤ T)
    (h : Dark ρ (placesAt r α c t l) (aimsAt r α c t l)) (hk : Eye r α c t l) :
    ∃ W, (∃ f, hts l (placesAt r α c t) f = W) ∧ (∀ f, W ≤ hts l (placesAt r α c t) f) ∧
      Brk (palette w.1.col).card (δ / α) W (placesAt r α c t l) (aimsAt r α c (t + 1) l) := by
  obtain ⟨hc, hl⟩ := P.cells t h1
  obtain ⟨k1, k2, k3, Q, σ, z, hσ, hQ, hs, hTo⟩ := hk
  have hW := P.wait t h1 h3
  have hF := (P.fine t h1 h3).2
  have hv := (dark_lit ho hn hle hc hl hW hF (P.high h1 h3) h).2
  exact (look_break ho (by omega) hc hl hW (div_pos hδ (P.fr t h1).1).le hσ hQ hs hTo hv).2

/-- After such a look the move is a move of a break. -/
theorem mode_eye (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (h1 : s ≤ t) (h3 : t ≤ T)
    (h : Dark ρ (placesAt r α c t l) (aimsAt r α c t l)) (hk : Eye r α c t l) :
    Mode (palette w.1.col).card (placesAt r α c (t + 1)) ρ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) := by
  obtain ⟨hc, hl⟩ := P.cells t h1
  obtain ⟨W, ⟨f, hf⟩, -, hB⟩ := P.dark_look hδ h1 h3 h hk
  rw [hk.1]
  exact hB.mode ((inner_ne ho (by omega) hc hl).2 f.2) hf (hf ▸ (P.foll t h1 h3 f).2.2)

theorem mode_next (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ t) (h3 : t < T) (h : Dark ρ (placesAt r α c t l) (aimsAt r α c t l))
    (hM : Mode (palette w.1.col).card (placesAt r α c t) ρ (placesAt r α c t l) (aimsAt r α c t l)) :
    Mode (palette w.1.col).card (placesAt r α c (t + 1)) ρ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) ∧
      ((placesAt r α c t l).1 ≠ 0 → (placesAt r α c (t + 1) l).1 ≠ 0) := by
  have h5 : 5 ≤ w.1.n := by omega
  rcases robot_eye hδ hr h5 h2 (P.fr t h1) l with ⟨β, b0, b1, k, k'⟩ | hk
  · refine ⟨?_, fun h0 h' => ?_⟩
    · rw [k']
      refine mode_mono (mode_go b0 b1 k hM) fun f hf _ => ?_
      have hfl := (inner_ne ho h5 (P.cells t h1).1 (P.cells t h1).2).1 hf
      exact ⟨(inner_ne ho h5 (P.cells (t + 1) (by omega)).1 (P.cells (t + 1) (by omega)).2).2 hfl, P.fall hδ hr h2 h1 h3.le ⟨f, hfl⟩⟩
    · have := (mode_step b0 b1 k h0 hM).2.1
      rw [h', mul_zero] at this; exact lt_irrefl _ this
  · exact ⟨P.mode_eye hδ h1 h3.le h hk, fun h0 => by rw [hk.1]; exact h0⟩

/-- **Out of reach and off the middle column**, the break ends. -/
theorem still_from (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ a) (h : Dark ρ (placesAt r α c a l) (aimsAt r α c a l))
    (hM : Mode (palette w.1.col).card (placesAt r α c a) ρ (placesAt r α c a l) (aimsAt r α c a l)) (h0 : (placesAt r α c a l).1 ≠ 0)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N + N) a T) : False := by
  have h5 : 5 ≤ w.1.n := by omega
  have key : ∀ t ≥ a, t ≤ T → Mode (palette w.1.col).card (placesAt r α c t) ρ (placesAt r α c t l) (aimsAt r α c t l) ∧
      (placesAt r α c t l).1 ≠ 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨hM, h0⟩
    | succ t ht ih =>
      intro hh
      obtain ⟨a1, a3⟩ := ih (by omega)
      obtain ⟨b1, b3⟩ := P.mode_next hδ hr h2 (h1.trans ht) (by omega) (P.dark_on hδ hr h2 h1 h ht (by omega)) a1
      exact ⟨b1, b3 a3⟩
  refine still_ends (ρ := ρ) (l := l) hδ hr ho h5 h2 (P.fr a h1) (fun t ht htT => ?_) (fun t ht htT => ?_) hN hT
  · have st := h1.trans ht
    obtain ⟨hc, hl⟩ := P.cells t st
    have hL := P.lead t st htT
    obtain ⟨d1, d3⟩ := dark_lit ho hn hle hc hl (P.wait t st htT) (P.fine t st htT).2 (P.high st htT) (P.dark_on hδ hr h2 h1 h ht htT)
    exact ⟨⟨hl, (key t ht htT).2, hL.top.1, hL.deep, (key t ht htT).1, fun f hf => P.foll t st htT ⟨f, (inner_ne ho h5 hc hl).1 hf⟩⟩,
      P.wait t st htT, d3, d1⟩
  · have hL := P.lead t (h1.trans ht) htT
    rcases P.dark_on hδ hr h2 h1 h ht htT with ⟨b1, b3⟩ | ⟨t', ht', b1, b3⟩
    · constructor <;> linarith [abs_nonneg (placesAt r α c t l).1, abs_nonneg (aimsAt r α c t l).1]
    · rw [abs_side ht' (by linarith), abs_side ht' (by linarith)]
      constructor <;> linarith [hL.top.1, hL.top.2]

/-- **After one epoch out of reach the followers rest.** -/
theorem dark_rest (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ a) (h : Dark ρ (placesAt r α c a l) (aimsAt r α c a l)) (hT : r.EpochsBetween 1 a b) (f : Team' l) :
    ∀ t ≥ b, t ≤ T → hts l (placesAt r α c t) f = hts l (placesAt r α c b) f := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨u, hu, hub⟩ := hT
  have hub : u ≤ b := hub
  obtain ⟨v, v', a1, a2, a3, a4, -⟩ := hu.2 f.1
  have step : ∀ t ≥ a, t < T → (Eye r α c t f.1 ∨ hts l (aimsAt r α c t) f = hts l (placesAt r α c t) f) →
      hts l (aimsAt r α c (t + 1)) f = hts l (placesAt r α c (t + 1)) f ∧ hts l (placesAt r α c (t + 1)) f = hts l (placesAt r α c t) f := by
    intro t ht htT hh
    have st := h1.trans ht
    obtain ⟨hc, hl⟩ := P.cells t st
    have look : Eye r α c t f.1 → hts l (aimsAt r α c (t + 1)) f = hts l (placesAt r α c (t + 1)) f ∧
        hts l (placesAt r α c (t + 1)) f = hts l (placesAt r α c t) f := by
      rintro ⟨k1, -, -, Q, σ, z, -, hQ, hs, hTo⟩
      have d1 := (dark_lit ho hn hle hc hl (P.wait t st htT.le) (P.fine t st htT.le).2 (P.high st htT.le)
        (P.dark_on hδ hr h2 h1 h ht htT.le)).1
      rw [dark_stays (d1 f.1) (P.wait t st htT.le) hQ hs ((inner_ne ho h5 hc hl).2 f.2)] at hTo
      obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (placesAt r α c t f.1).2) (div_pos hδ (P.fr t st).1).le (by rwa [sub_self]) le_rfl
      unfold hts; rw [k1]; exact ⟨le_antisymm c3 c2, rfl⟩
    rcases hh with hk | hh
    · exact look hk
    rcases robot_eye hδ hr h5 h2 (P.fr t st) f.1 with ⟨β, b0, b1, k, k'⟩ | hk
    · have hh : (aimsAt r α c t f.1).2 = (placesAt r α c t f.1).2 := hh
      have : (placesAt r α c (t + 1) f.1).2 = (placesAt r α c t f.1).2 := by rw [k, part_snd, hh]; ring
      unfold hts; rw [k', this]; exact ⟨hh, rfl⟩
    · exact look hk
  have rest : ∀ t ≥ v + 1, t ≤ T → hts l (aimsAt r α c t) f = hts l (placesAt r α c t) f := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun hh => (step v a1 (by omega) (.inl (look_sign hδ hr h5 h2 (P.fr v (h1.trans a1)) a4))).1
    | succ t ht ih => exact fun hh => (step t (by omega) (by omega) (.inr (ih (by omega)))).1
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ t ht ih => exact fun hh => (step t (by omega) (by omega) (.inr (rest t (by omega) (by omega)))).2.trans (ih (by omega))

/-- **A leader out of reach ends the start** within `3 N + 5` epochs, also from the middle column. -/
theorem dark_ends (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ a) (h : Dark ρ (placesAt r α c a l) (aimsAt r α c a l))
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10))
    (hT : r.EpochsBetween (1 + (1 + (N + (1 + (1 + (1 + N + N)))))) a T) : False := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq : 0 < δ / α := div_pos hδ (P.fr a h1).1
  set κ := (palette w.1.col).card with hκ
  obtain ⟨M, hM, hT⟩ := epochs_add 1 hT
  obtain ⟨A, hA, hT⟩ := epochs_add 1 hT
  obtain ⟨B, hB, hT⟩ := epochs_add N hT
  obtain ⟨C, hC, hT⟩ := epochs_add 1 hT
  obtain ⟨D, hD, hT⟩ := epochs_add 1 hT
  have aM := epochs_le hM
  have MA := epochs_le hA
  have AB := epochs_le hB
  have BC := epochs_le hC
  have CD := epochs_le hD
  have DT := epochs_le hT
  have dk := fun t (ht : a ≤ t) (htT : t ≤ T) => P.dark_on hδ hr h2 h1 h ht htT
  -- after the first look the move is a move of a break
  have mode : ∀ t ≥ M, t ≤ T → Mode κ (placesAt r α c t) ρ (placesAt r α c t l) (aimsAt r α c t l) := by
    obtain ⟨u, hu, huM⟩ := hM
    have huM : u ≤ M := huM
    obtain ⟨v, v', a1, a2, a3, a4, -⟩ := hu.2 l
    have : ∀ t ≥ v + 1, t ≤ T → Mode κ (placesAt r α c t) ρ (placesAt r α c t l) (aimsAt r α c t l) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun hh => P.mode_eye hδ (by omega) (by omega) (dk v a1 (by omega)) (look_sign hδ hr h5 h2 (P.fr v (by omega)) a4)
      | succ t ht ih => exact fun hh => (P.mode_next hδ hr h2 (by omega) (by omega) (dk t (by omega) (by omega)) (ih (by omega))).1
    exact fun t ht => this t (by omega)
  have col : ∀ t, M ≤ t → t ≤ D → (placesAt r α c t l).1 = 0 := fun t ht htD => by
    by_contra h0
    exact P.still_from hδ hr h2 (by omega) (dk t (by omega) (by omega)) (mode t ht (by omega)) h0 hN (epochs_earlier htD hT)
  have col' : ∀ t, M ≤ t → t ≤ C → (aimsAt r α c t l).1 = 0 := fun t ht htC => by
    obtain ⟨t', c1, c2, c3, -⟩ := arrive hδ hr h5 h2 (fun u hu => P.fr u (by omega)) l (epochs_earlier htC hD)
    rw [← c3]; exact col t' (by omega) c2
  have rest := P.dark_rest hδ hr h2 (by omega : s ≤ M) (dk M aM (by omega)) hA
  -- the least height of a follower
  obtain ⟨f₀, -, -⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) 1 (.inl rfl)
  have : Nonempty (Team' l) := ⟨f₀⟩
  obtain ⟨g, hg⟩ := Finite.exists_min (hts l (placesAt r α c A))
  set W := hts l (placesAt r α c A) g with hW
  have hWρ : ρ - κ - 3 / 5 ≤ W := (P.foll A (by omega) (by omega) g).1.trans (P.foll A (by omega) (by omega) g).2.1
  have look : ∀ t, A ≤ t → t < C → Eye r α c t l → W < (placesAt r α c t l).2 + 2 * κ + 2 ∧
      (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 ∧
      (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) ≤ max 0 ((placesAt r α c t l).2 - (W - 2 * κ - 2) - δ / α) := by
    intro t ht htC hk
    obtain ⟨V, ⟨f, hf⟩, hmin, hBr⟩ := P.dark_look hδ (by omega) (by omega) (dk t (by omega) (by omega)) hk
    have eV : V = W := by
      refine le_antisymm ?_ ?_
      · have := hmin g; rwa [rest g t ht (by omega)] at this
      · rw [← hf, rest f t ht (by omega)]; exact hg f
    subst eV
    have c1 := col t (by omega) (by omega)
    have c3 := col' (t + 1) (by omega) (by omega)
    unfold Brk at hBr
    rw [c1, c3, abs_zero] at hBr
    rcases hBr with ⟨-, -, -, -, -, h⟩ | ⟨-, -, -, ⟨-, -, h⟩ | ⟨h, -⟩⟩ | ⟨-, h, -, -, h', h''⟩
    · rcases le_max_iff.1 h with h | h <;> linarith
    · rcases le_max_iff.1 h with h | h <;> linarith
    · norm_num at h
    · exact ⟨h, h', h''⟩
  have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
  have sink : ∀ t, A ≤ t → t < C → (aimsAt r α c (t + 1) l).2 ≤ (aimsAt r α c t l).2 ∧
      (placesAt r α c (t + 1) l).2 ≤ max (placesAt r α c t l).2 (aimsAt r α c t l).2 := by
    intro t ht htC
    rcases robot_eye hδ hr h5 h2 (P.fr t (by omega)) l with ⟨β, b0, b1, k, k'⟩ | hk
    · rw [k', k, part_snd]; exact ⟨le_rfl, part_le_max b0 b1⟩
    · rw [hk.1, hk.2.1]; exact ⟨(look t ht htC hk).2.1, le_max_left _ _⟩
  have f := epochs_falls (i := l) hd0 (X := fun t => (placesAt r α c t l).2 - (W - 2 * κ - 2))
    (Y := fun t => (aimsAt r α c t l).2 - (W - 2 * κ - 2)) N hB
    (fun t h1 h3 => by
      obtain ⟨c1, c3⟩ := sink t h1 (by omega)
      refine ⟨by linarith, ?_⟩
      rcases le_max_iff.1 c3 with c3 | c3
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith))
    (fun t h1 h3 => ⟨fun hk => ?_, fun hk => by simp only [completes_aims hk]⟩)
  swap
  · have := (look t h1 (by omega) (look_sign hδ hr h5 h2 (P.fr t (by omega)) hk)).2.2
    exact this.trans (max_le_max le_rfl (by linarith [min_le_left (δ / α) (1 / 10)]))
  have b1 : max ((placesAt r α c A l).2 - (W - 2 * κ - 2)) ((aimsAt r α c A l).2 - (W - 2 * κ - 2)) - N * min (δ / α) (1 / 10) ≤ 0 := by
    have hL := (P.lead A (by omega) (by omega)).top
    rw [sub_nonpos]
    refine (max_le ?_ ?_).trans hN <;> linarith [hL.1, hL.2]
  rw [max_eq_left b1] at f
  have low : ∀ t ≥ B, t ≤ C → (placesAt r α c t l).2 ≤ W - 2 * κ - 2 ∧ (aimsAt r α c t l).2 ≤ W - 2 * κ - 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨by linarith [(le_max_left _ _).trans f], by linarith [(le_max_right _ _).trans f]⟩
    | succ t ht ih =>
      intro hh
      obtain ⟨i1, i3⟩ := ih (by omega)
      obtain ⟨c1, c3⟩ := sink t (by omega) (by omega)
      exact ⟨c3.trans (max_le i1 i3), c1.trans i3⟩
  obtain ⟨u, hu, huC⟩ := hC
  have huC : u ≤ C := huC
  obtain ⟨v, v', a1, a2, a3, a4, -⟩ := hu.2 l
  have := (look v (by omega) (by omega) (look_sign hδ hr h5 h2 (P.fr v (by omega)) a4)).1
  linarith [(low v a1 (by omega)).1]

end Phase

/-! ## After the first epoch: one height, and stretches without a class change -/

namespace Phase

variable {ho : Odd w.1.n} {hn : 7 ≤ w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} {hle : ((e l : ℕ) : ℝ) = half w.1.n}

/-- **After one epoch the followers at distance 3 or more rest.** -/
theorem far_rest (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hT : r.EpochsBetween 1 s b) (f : Team' l) (hf : 3 ≤ |(geo ho hn w.1.col hle).u f|) :
    ∀ t ≥ b, t ≤ T → hts l (placesAt r α c t) f = hts l (placesAt r α c b) f := by
  have h5 : 5 ≤ w.1.n := by omega
  have aim : ∀ t ≥ s, t ≤ T → hts l (aimsAt r α c t) f = hts l (aimsAt r α c s) f := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ t ht ih => exact fun hh => (P.far t ht (by omega) f hf).2.trans (ih (by omega))
  obtain ⟨v, sv, vb, e1, -⟩ := arrive hδ hr h5 h2 P.fr f.1 hT
  have e1 : hts l (placesAt r α c v) f = hts l (aimsAt r α c s) f := by unfold hts; rw [e1]
  have rest : ∀ t ≥ v, t ≤ T → hts l (placesAt r α c t) f = hts l (aimsAt r α c s) f := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => e1
    | succ t ht ih =>
      intro hh
      have i1 := ih (by omega)
      refine le_antisymm ((P.fall hδ hr h2 (by omega) (by omega) f).trans i1.le) ?_
      rw [← aim (t + 1) (by omega) hh]
      exact (P.foll (t + 1) (by omega) hh f).2.1
  exact fun t ht hh => (rest t (by omega) hh).trans (rest b vb (by omega)).symm

/-- **After one epoch there is one height for all later views**: the greatest height of a follower at distance 3 or more. -/
theorem top_ex (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hT : r.EpochsBetween 1 s b) : ∃ Z, ∀ t ≥ b, t ≤ T → Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) := by
  obtain ⟨g, -, hg⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) 3 (.inr (.inr rfl))
  obtain ⟨f, hf, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun f => 3 ≤ |(geo ho hn w.1.col hle).u f|)
    (hts l (placesAt r α c b)) ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.ge⟩⟩
  have hf := (Finset.mem_filter.1 hf).2
  refine ⟨hts l (placesAt r α c b) f, fun t ht htT => ⟨fun f' hf' => ?_, f, hf, P.far_rest hδ hr h2 hT f hf t ht htT⟩⟩
  rw [P.far_rest hδ hr h2 hT f' hf' t ht htT]
  exact hm f' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf'⟩)

theorem top_near (P : Phase r α c ρ ho hn hle s T) (h1 : s ≤ t) (h3 : t ≤ T) (hZ : Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t))) :
    ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ := by
  obtain ⟨-, f, f3, rfl⟩ := hZ
  exact ⟨P.high h1 h3 f f3, (P.foll t h1 h3 f).2.2⟩

/-- **A look of the leader in a good state** is good, under the same height. -/
theorem sees_look (P : Phase r α c ρ ho hn hle s T) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ t) (h3 : t ≤ T) (hZ : Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t))) (hk : Eye r α c t l)
    (h : (geo ho hn w.1.col hle).Fit (hts l (placesAt r α c t)) (placesAt r α c t l) Z) :
    (geo ho hn w.1.col hle).Sees (hts l (placesAt r α c t)) (placesAt r α c t l) (aimsAt r α c (t + 1) l) Z := by
  obtain ⟨hc, hl⟩ := P.cells t h1
  obtain ⟨-, -, -, Q, σ, z, -, hQ, hs, hTo⟩ := hk
  obtain ⟨Ξ, hS⟩ := look_fit ho hn hle hc h2 w.2.2.2 hl (P.fine t h1 h3).2 hQ hs hTo h
  obtain rfl := snd_top hS.snd (P.high h1 h3) (P.lead t h1 h3).top.1 hZ
  exact hS

/-- **While no follower changes its class, a leader with a good view keeps good views**, for one event. -/
theorem sees_next (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ t) (h3 : t < T) (hZ : Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)))
    (hC : ∀ f, cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c (t + 1))) f = cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) f)
    (h : (geo ho hn w.1.col hle).Sees (hts l (placesAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) Z) :
    (geo ho hn w.1.col hle).Sees (hts l (placesAt r α c (t + 1))) (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) Z := by
  refine sees_fall ?_ (P.fall hδ hr h2 h1 h3.le) hC
  rcases robot_eye hδ hr (by omega) h2 (P.fr t h1) l with ⟨β, b0, b1, k, k'⟩ | hk
  · rw [k']; exact sees_go (β := β) h ⟨by rw [k, part_fst], by rw [k, part_snd]⟩ b0 b1
  · rw [hk.1]
    rw [hk.2.1] at h
    exact P.sees_look h2 h1 h3.le hZ hk (sees_fit h)

/-- One event leaves the follower `f` no old target. -/
theorem tidy_event (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ t) (h3 : t < T) (hZ : Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)))
    (h : (geo ho hn w.1.col hle).Sees (hts l (placesAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) Z) (f : Team' l)
    (hf : Eye r α c t f.1 ∨ Tidy (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) f) :
    Tidy (geo ho hn w.1.col hle) Z (hts l (placesAt r α c (t + 1))) (hts l (aimsAt r α c (t + 1))) (placesAt r α c (t + 1) l)
      (aimsAt r α c (t + 1) l) f := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨hc, hl⟩ := P.cells t h1
  have look : Eye r α c t f.1 → Tidy (geo ho hn w.1.col hle) Z (hts l (placesAt r α c (t + 1))) (hts l (aimsAt r α c (t + 1)))
      (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) f := by
    rintro ⟨k1, k2, k3, Q, σ, z, -, hQ, hs, hTo⟩
    rw [k1, k3 l (Ne.symm f.2)]
    rcases foll_event ho hn hle hc hl (P.wait t h1 h3.le) (P.fine t h1 h3.le).2 (div_pos hδ (P.fr t h1).1).le f hQ hs hTo with hk | ⟨Ξ, k, Ξ', hC, hS⟩
    · exact .inl hk
    · obtain rfl := call_top hC hS (P.high h1 h3.le) (P.lead t h1 h3.le).top.1 hZ
      exact tidy_called h hC
  rcases hf with hf | hf
  · exact look hf
  rcases event hδ hr h5 h2 (P.fr t h1) with ⟨k1, k3⟩ | ⟨i, β, b0, b1, hi, hne, k3⟩ | ⟨i, hk⟩
  · rw [k1, k3]; exact hf
  · rw [k3]
    by_cases hil : i = l
    · subst hil
      have e1 : hts i (placesAt r α c (t + 1)) = hts i (placesAt r α c t) := funext fun f => by unfold hts; rw [hne f.1 f.2]
      rw [e1]
      exact tidy_go (β := β) hf ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩
    · rw [hne l (Ne.symm hil)]
      refine hf.imp (fun h => ?_) id
      have h : (aimsAt r α c t f.1).2 = (placesAt r α c t f.1).2 := h
      show (aimsAt r α c t f.1).2 = (placesAt r α c (t + 1) f.1).2
      rw [SevenColumnFixed.move_rest h hi hne, h]
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i (aimsAt r α c (t + 1)) = hts i (aimsAt r α c t) := funext fun f => by unfold hts; rw [hk.2.2.1 f.1 f.2]
      rw [hk.1, e1]
      rw [hk.2.1] at h hf
      exact tidy_sees (P.foll t h1 h3.le f).2.1 hf (P.sees_look h2 h1 h3.le hZ hk (sees_fit h))
    · by_cases hfi : f.1 = i
      · exact look (hfi ▸ hk)
      · have e3 : hts l (aimsAt r α c (t + 1)) f = hts l (aimsAt r α c t) f := by unfold hts; rw [hk.2.2.1 f.1 hfi]
        rw [hk.1, hk.2.2.1 l (Ne.symm hil)]
        unfold Tidy
        rw [e3]; exact hf

theorem cells_aims {t : ℕ} (hn : 5 ≤ w.1.n) (hFr : Framed α c (r.posAt t) (aimAt r t)) (hc : Cells (placesAt r α c t) e) : Cells (aimsAt r α c t) e := by
  obtain ⟨-, e', he⟩ := hFr
  have : e' = e := by
    refine Equiv.ext fun j => Fin.ext ?_
    rcases inner_or hn hc j with hj | ⟨b, hj⟩
    · have q1 := inner_at hn hc hj
      have q2 := inner_at (e := e') hn (fun j => (he j).1) hj
      have : ((e' j : ℕ) : ℝ) = (e j : ℕ) := by linarith
      exact_mod_cast this
    · have q1 := ((lead_iff hn hc).1 hj).2
      have q2 := ((lead_iff (e := e') hn fun j => (he j).1).1 hj).2
      have : ((e' j : ℕ) : ℝ) = (e j : ℕ) := by linarith
      exact_mod_cast this
  rw [← this]; exact fun j => (he j).2

/-- **A leader with good views for two epochs ends the start**: a service in order, targets included. -/
theorem good_ends (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ a) (hbT : b ≤ T) (hZ : ∀ t ≥ a, t ≤ b → Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)))
    (hS : ∀ t ≥ a, t ≤ b → (geo ho hn w.1.col hle).Sees (hts l (placesAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) Z)
    (hT : r.EpochsBetween (1 + 1) a b) : False := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨B, hB, hC⟩ := epochs_add 1 hT
  obtain ⟨u, hu, huB⟩ := hB
  obtain ⟨u', hu', hub⟩ := hC
  have huB : u ≤ B := huB
  have hub : u' ≤ b := hub
  have aB := hu.1.trans huB
  obtain ⟨v, v', Bv, vv, vu, hv, -⟩ := hu'.2 l
  have tidy : ∀ f : Team' l, Tidy (geo ho hn w.1.col hle) Z (hts l (placesAt r α c v)) (hts l (aimsAt r α c v)) (placesAt r α c v l)
      (aimsAt r α c v l) f := by
    intro f
    obtain ⟨p, p', ap, pp, pu, hp, -⟩ := hu.2 f.1
    have key : ∀ t ≥ p + 1, t ≤ v → Tidy (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l)
        (aimsAt r α c t l) f := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro hh
        exact P.tidy_event hδ hr h2 (by omega) (by omega) (hZ p ap (by omega)) (hS p ap (by omega)) f
          (.inl (look_sign hδ hr h5 h2 (P.fr p (by omega)) hp))
      | succ t ht ih =>
        intro hh
        exact P.tidy_event hδ hr h2 (by omega) (by omega) (hZ t (by omega) (by omega)) (hS t (by omega) (by omega)) f
          (.inr (ih (by omega)))
    exact key v (by omega) le_rfl
  have sv : s ≤ v := by omega
  have vT : v ≤ T := by omega
  have hy := (look_sign hδ hr h5 h2 (P.fr v sv) hv).2.1
  obtain ⟨hc, hl⟩ := P.cells v sv
  have hSv := hS v (by omega) (by omega)
  obtain ⟨hN, hI⟩ := tidy_order ho hn hle hc (cells_aims h5 (P.fr v sv) hc) h2 w.2.2.2 hl (fun f => (P.foll v sv vT f).2.1) hSv.snd.le hy
    (sees_fit hSv) tidy
  refine (P.fine v sv vT).1 ⟨.inl ((Six.Service.clean_iff h5 h2 w.2.2.2).2 ⟨P.fr v sv, fun b l' hl' => ?_, Z, hI⟩), SevenRow.close_of fun i => ?_⟩
  · have hl' : Leads (placesAt r α c v) b l' := hl'
    obtain rfl := (base_odd ho).1 hl'.1
    obtain rfl := lead_one h5 hc hl' hl
    exact hN
  · have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    by_cases hi : i = l
    · subst hi
      have b1 := hSv.snd.box
      have b3 := P.top_near sv vT (hZ v (by omega) (by omega))
      rw [hy]
      exact ⟨by linarith, le_rfl, (P.lead v sv vT).top.1⟩
    · obtain ⟨q1, q2, q3⟩ := P.foll v sv vT ⟨i, hi⟩
      exact ⟨(by linarith : ρ - 3 * ((palette w.1.col).card : ℝ) - 5 / 2 ≤ hts l (aimsAt r α c v) ⟨i, hi⟩), q2, q3⟩

/-- `p` is on the way home to `(0, Z)`. -/
def Way (Z : ℝ) (p : ℝ × ℝ) : Prop := p.2 = Z + |p.1| / 4 ∧ |p.1| ≤ 2 / 5

/-- **A homecoming ends with a good view**, within `N` epochs, if no follower changes its class. -/
theorem home_ends (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ a) (hbT : b ≤ T) (hX : ∀ t ≥ a, t ≤ b → ∀ f, hts l (placesAt r α c t) f = Z)
    (hS : ∀ t ≥ a, t ≤ b → ¬ (geo ho hn w.1.col hle).Sees (hts l (placesAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) Z)
    (hW : Way Z (placesAt r α c a l) ∧ Way Z (aimsAt r α c a l) ∧ 0 ≤ (placesAt r α c a l).1 * (aimsAt r α c a l).1)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween N a b) : False := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq : 0 < δ / α := div_pos hδ (P.fr a h1).1
  obtain ⟨g, -, -⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) 1 (.inl rfl)
  have look : ∀ t ≥ a, t < b → Way Z (placesAt r α c t l) → Eye r α c t l → Way Z (aimsAt r α c (t + 1) l) ∧
      0 ≤ (placesAt r α c t l).1 * (aimsAt r α c (t + 1) l).1 ∧ |(aimsAt r α c (t + 1) l).1| ≤ |(placesAt r α c t l).1| ∧
      |(aimsAt r α c (t + 1) l).1| ≤ max 0 (|(placesAt r α c t l).1| - min (δ / α) (1 / 10) / 2) := by
    rintro t ht htb ⟨w1, w3⟩ hk
    obtain ⟨hc, hl⟩ := P.cells t (by omega)
    have hXt := hX t ht htb.le
    have h0 : (placesAt r α c t l).1 ≠ 0 := fun h0 => by
      refine hS t ht htb.le ?_
      rw [hk.2.1]
      exact sees_home hXt h0 (by rw [w1, h0, abs_zero]; ring)
    obtain ⟨-, -, -, Q, σ, z, -, hQ, hs, hTo⟩ := hk
    have hH : HomeAt w.1.n (Finset.univ.image (placesAt r α c t)) Z := by
      refine (homeAt_iff (image_places _)).2 ⟨fun f hf => ?_, fun b l' hl' => ?_, 0, l, hl, h0⟩
      · rw [add_zero]; exact hXt ⟨f, (inner_ne ho h5 hc hl).1 hf⟩
      · obtain rfl := (base_odd ho).1 hl'.1
        rw [lead_one h5 hc hl' hl, offs_mid, add_zero]
        exact ⟨⟨abs_nonneg _, w3⟩, w1⟩
    obtain ⟨H, β, k1, -, -, -, ⟨b0, b1⟩, k5, k6⟩ := look_home ho h5 hc hl (P.wait t (by omega) (by omega)) hQ hs hTo ⟨Z, hH⟩
    obtain rfl : H = Z := (k1 g).symm.trans (hXt g)
    have e1 : (aimsAt r α c (t + 1) l).1 = (1 - β) * (placesAt r α c t l).1 := by rw [k5, part_fst]; ring
    have e2 : (aimsAt r α c (t + 1) l).2 = H + (1 - β) * (|(placesAt r α c t l).1| / 4) := by rw [k5, part_snd, w1]; ring
    have e3 : |(aimsAt r α c (t + 1) l).1| = (1 - β) * |(placesAt r α c t l).1| := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
    have p0 := abs_nonneg (placesAt r α c t l).1
    have e4 : |(aimsAt r α c (t + 1) l).1| ≤ |(placesAt r α c t l).1| := by rw [e3]; nlinarith [mul_nonneg b0 p0]
    refine ⟨⟨by rw [e2, e3]; ring, e4.trans w3⟩, ?_, e4, ?_⟩
    · rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg (placesAt r α c t l).1)]
    · rcases k6 with rfl | k6
      · exact le_max_of_le_left (by rw [e3]; simp)
      · refine le_max_of_le_right ?_
        unfold Six.Service.sqDist at k6
        rw [e1, e2, w1] at k6
        have k7 : (δ / α) ^ 2 ≤ (2 * (β * |(placesAt r α c t l).1|)) ^ 2 := by
          refine k6.trans ?_
          have : (placesAt r α c t l).1 ^ 2 = |(placesAt r α c t l).1| ^ 2 := (sq_abs _).symm
          nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg (placesAt r α c t l).1)]
        have k8 := (sq_le_sq₀ hq.le (by positivity)).1 k7
        rw [e3]
        linarith [min_le_left (δ / α) (1 / 10)]
  have key : ∀ t ≥ a, t ≤ b → Way Z (placesAt r α c t l) ∧ Way Z (aimsAt r α c t l) ∧ 0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hW
    | succ t ht ih =>
      intro hh
      obtain ⟨i1, i3, i4⟩ := ih (by omega)
      rcases robot_eye hδ hr h5 h2 (P.fr t (by omega)) l with ⟨β, b0, b1, k, k'⟩ | hk
      · rw [k']
        have e3 : |(placesAt r α c (t + 1) l).1| = |(placesAt r α c t l).1| + β * (|(aimsAt r α c t l).1| - |(placesAt r α c t l).1|) := by
          rw [k, part_fst, abs_mix i4 b0 b1]
        refine ⟨⟨?_, ?_⟩, i3, ?_⟩
        · rw [e3, k, part_snd, i1.1, i3.1]; ring
        · rw [e3]; exact mix_high b0 b1 i1.2 i3.2
        · rw [k, part_fst]; exact (side_mix i4 b0 b1).1
      · obtain ⟨j1, j3, -⟩ := look t ht (by omega) i1 hk
        rw [hk.1]; exact ⟨i1, j1, j3⟩
  have hd0 : 0 ≤ min (δ / α) (1 / 10) / 2 := div_nonneg (le_min hq.le (by norm_num)) (by norm_num)
  have f := epochs_falls (i := l) hd0 (X := fun t => |(placesAt r α c t l).1|) (Y := fun t => |(aimsAt r α c t l).1|) N hT
    (fun t ht htb => by
      obtain ⟨i1, -, i4⟩ := key t ht htb.le
      rcases robot_eye hδ hr h5 h2 (P.fr t (by omega)) l with ⟨β, b0, b1, k, k'⟩ | hk
      · refine ⟨by simp only [k']; exact le_rfl, ?_⟩
        show |(placesAt r α c (t + 1) l).1| ≤ _
        rw [k, part_fst, abs_mix i4 b0 b1]; exact part_le_max b0 b1
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        show |(aimsAt r α c (t + 1) l).1| ≤ |(aimsAt r α c t l).1|
        rw [hk.2.1]; exact (look t ht htb i1 hk).2.2.1)
    (fun t ht htb => ⟨fun hk => (look t ht htb (key t ht htb.le).1 (look_sign hδ hr h5 h2 (P.fr t (by omega)) hk)).2.2.2,
      fun hk => by simp only [completes_aims hk]⟩)
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have b1 : max |(placesAt r α c a l).1| |(aimsAt r α c a l).1| - N * (min (δ / α) (1 / 10) / 2) ≤ 0 := by
    rw [sub_nonpos]
    have : (3 : ℝ) / 2 ≤ N * (min (δ / α) (1 / 10) / 2) := by linarith
    exact (max_le hW.1.2 hW.2.1.2).trans (by linarith)
  rw [max_eq_left b1] at f
  have ab := epochs_le hT
  obtain ⟨i1, i3, -⟩ := key b ab le_rfl
  have p1 : (placesAt r α c b l).1 = 0 := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans f) (abs_nonneg _))
  have p2 : (aimsAt r α c b l).1 = 0 := abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans f) (abs_nonneg _))
  have e2 : (placesAt r α c b l).2 = Z := by rw [i1.1, p1, abs_zero]; ring
  have e3 : (aimsAt r α c b l).2 = Z := by rw [i3.1, p2, abs_zero]; ring
  refine hS b ab le_rfl ?_
  rw [show aimsAt r α c b l = placesAt r α c b l from Prod.ext (p2.trans p1.symm) (e3.trans e2.symm)]
  exact sees_home (hX b ab le_rfl) p1 e2

/-- **Without a good view and without a class change the leader is out of reach** within `2 N + 2` epochs. -/
theorem bad_ends (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ a) (hbT : b < T) (hZ : ∀ t ≥ a, t ≤ b → Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)))
    (hC : ∀ t ≥ a, t ≤ b → ∀ f, cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) f = cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c a)) f)
    (hS : ∀ t ≥ a, t ≤ b → ¬ (geo ho hn w.1.col hle).Sees (hts l (placesAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) Z)
    (hD : ∀ t ≥ a, t ≤ b → ¬ Dark ρ (placesAt r α c t l) (aimsAt r α c t l))
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + (N + (1 + N))) a b) : False := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq : 0 < δ / α := div_pos hδ (P.fr a h1).1
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨A, hA, hT⟩ := epochs_add 1 hT
  obtain ⟨B, hB, hT⟩ := epochs_add N hT
  obtain ⟨C, hB', hT⟩ := epochs_add 1 hT
  have aA := epochs_le hA
  have AB := epochs_le hB
  have BC := epochs_le hB'
  have Cb := epochs_le hT
  -- a look is a homecoming or a break
  have cases : ∀ t ≥ a, t < b → Eye r α c t l →
      ((∀ f, hts l (placesAt r α c t) f = Z) ∧ Way Z (placesAt r α c t l) ∧ Way Z (aimsAt r α c (t + 1) l) ∧
        0 ≤ (placesAt r α c t l).1 * (aimsAt r α c (t + 1) l).1) ∨
      ∃ W, W ≤ ρ ∧ Brk (palette w.1.col).card (δ / α) W (placesAt r α c t l) (aimsAt r α c (t + 1) l) := by
    intro t ht htb hk
    obtain ⟨hc, hl⟩ := P.cells t (by omega)
    have hk' := hk
    obtain ⟨k1, -, -, Q, σ, z, hσ, hQ, hs, hTo⟩ := hk
    have hi := P.high (t := t) (by omega) (by omega)
    have hp := (P.lead t (by omega) (by omega)).top.1
    rcases look_any ho hn hle hc h2 w.2.2.2 hl (P.wait t (by omega) (by omega)) (P.fine t (by omega) (by omega)).2 hq.le hσ hQ hs hTo with
      ⟨H, β, k1, -, k3, k4, ⟨b0, b1⟩, k5, -⟩ | ⟨Ξ, hS'⟩ | ⟨-, W, ⟨f, hf⟩, -, hB⟩
    · left
      obtain ⟨-, g, -, hg⟩ := hZ t ht htb.le
      obtain rfl : H = Z := (k1 g).symm.trans hg
      have e1 : (aimsAt r α c (t + 1) l).1 = (1 - β) * (placesAt r α c t l).1 := by rw [k5, part_fst]; ring
      have e2 : (aimsAt r α c (t + 1) l).2 = H + (1 - β) * (|(placesAt r α c t l).1| / 4) := by rw [k5, part_snd, k4]; ring
      have e3 : |(aimsAt r α c (t + 1) l).1| = (1 - β) * |(placesAt r α c t l).1| := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
      have p0 := abs_nonneg (placesAt r α c t l).1
      refine ⟨k1, ⟨k4, k3.le⟩, ⟨by rw [e2, e3]; ring, by rw [e3]; nlinarith [mul_nonneg b0 p0]⟩, ?_⟩
      rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg (placesAt r α c t l).1)]
    · exfalso
      obtain rfl := snd_top hS'.snd hi hp (hZ t ht htb.le)
      refine hS (t + 1) (by omega) (by omega) ?_
      rw [k1]; exact hS'
    · exact .inr ⟨W, hf ▸ (P.foll t (by omega) (by omega) f).2.2, hB⟩
  by_cases hH : ∃ v, a ≤ v ∧ v < C ∧ Eye r α c v l ∧ (∀ f, hts l (placesAt r α c v) f = Z) ∧ Way Z (placesAt r α c v l) ∧
      Way Z (aimsAt r α c (v + 1) l) ∧ 0 ≤ (placesAt r α c v l).1 * (aimsAt r α c (v + 1) l).1
  · obtain ⟨v, av, vC, hk, k1, k3, k4, k5⟩ := hH
    refine P.home_ends (a := v + 1) (b := b) (Z := Z) hδ hr h2 (by omega) hbT.le (fun t ht htb f => ?_) (fun t ht htb => hS t (by omega) htb)
      (by rw [hk.1]; exact ⟨k3, k4, k5⟩) hN (epochs_earlier (by omega) hT)
    have c1 : cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c v)) f = 0 := by unfold cls; rw [ite_eq_left (k1 f).ge]
    have c3 := (hC t (by omega) htb f).trans ((hC v av (by omega) f).symm.trans c1)
    have le := (P.falls hδ hr h2 (by omega) (by omega : v ≤ t) (by omega) f).trans (k1 f).le
    rcases cls_eq (G := geo ho hn w.1.col hle) le with h | h | h | h
    · exact h.1
    all_goals exact absurd c3 (by omega)
  -- all looks before `C` are looks in a break
  have near : ∀ t ≥ a, t ≤ b → aimsAt r α c t l = placesAt r α c t l → |(placesAt r α c t l).1| < 2 / 5 ∧ ρ - 9 / 20 ≤ (placesAt r α c t l).2 := by
    intro t ht htb hy
    have hd := hD t ht htb
    rw [hy] at hd
    constructor
    · by_contra hh
      obtain ⟨t', ht', hs⟩ := side_ex (placesAt r α c t l).1
      rw [abs_side ht' hs] at hh
      exact hd (.inr ⟨t', ht', not_lt.1 hh, not_lt.1 hh⟩)
    · by_contra hh
      exact hd (.inl ⟨not_le.1 hh, not_le.1 hh⟩)
  have brk : ∀ t ≥ a, t < C → Eye r α c t l → ((aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 ∧
      0 ≤ (placesAt r α c t l).1 * (aimsAt r α c (t + 1) l).1 ∧ |(placesAt r α c t l).1| ≤ |(aimsAt r α c (t + 1) l).1|) ∧
      (|(aimsAt r α c (t + 1) l).1| < 2 / 5 → (aimsAt r α c (t + 1) l).2 + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) - (ρ - 9 / 20) ≤
        max 0 ((placesAt r α c t l).2 + (1 / 2 - |(placesAt r α c t l).1|) - (ρ - 9 / 20) - min (δ / α) (1 / 10))) := by
    intro t ht htC hk
    obtain ⟨n1, n3⟩ := near t ht (by omega) hk.2.1
    have m1 := min_le_left (δ / α) (1 / 10)
    rcases cases t ht (by omega) hk with h | ⟨W, hW, hB⟩
    · exact absurd ⟨t, ht, htC, hk, h⟩ hH
    rcases hB with ⟨-, -, a1, a3, a4, a5⟩ | ⟨a1, -⟩ | ⟨-, -, a1, a3, a4, a5⟩
    · refine ⟨⟨a1.le, a3, a4⟩, fun h => le_max_of_le_right ?_⟩
      rcases le_max_iff.1 a5 with a5 | a5 <;> linarith
    · linarith
    · rw [a1]
      refine ⟨⟨a4, mul_self_nonneg _, le_rfl⟩, fun _ => ?_⟩
      rcases le_max_iff.1 a5 with a5 | a5
      · exact le_max_of_le_left (by linarith [abs_nonneg (placesAt r α c t l).1])
      · exact le_max_of_le_right (by linarith)
  have way : ∀ t ≥ A, t ≤ C → (aimsAt r α c t l).2 ≤ (placesAt r α c t l).2 ∧
      0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 ∧ |(placesAt r α c t l).1| ≤ |(aimsAt r α c t l).1| := by
    obtain ⟨u, hu, huA⟩ := hA
    have huA : u ≤ A := huA
    obtain ⟨v, v', a1, a2, a3, a4, -⟩ := hu.2 l
    have : ∀ t ≥ v + 1, t ≤ C → (aimsAt r α c t l).2 ≤ (placesAt r α c t l).2 ∧
        0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 ∧ |(placesAt r α c t l).1| ≤ |(aimsAt r α c t l).1| := by
      have eye : ∀ t ≥ a, t < C → Eye r α c t l → (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c (t + 1) l).2 ∧
          0 ≤ (placesAt r α c (t + 1) l).1 * (aimsAt r α c (t + 1) l).1 ∧ |(placesAt r α c (t + 1) l).1| ≤ |(aimsAt r α c (t + 1) l).1| :=
        fun t ht htC hk => by have := (brk t ht htC hk).1; rwa [← hk.1] at this
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun hh => eye v a1 (by omega) (look_sign hδ hr h5 h2 (P.fr v (by omega)) a4)
      | succ t ht ih =>
        intro hh
        obtain ⟨i1, i3, i4⟩ := ih (by omega)
        rcases robot_eye hδ hr h5 h2 (P.fr t (by omega)) l with ⟨β, b0, b1, k, k'⟩ | hk
        · rw [k', k, part_fst, part_snd, abs_mix i3 b0 b1]
          exact ⟨mix_low b0 b1 i1 le_rfl, (side_mix i3 b0 b1).1, mix_high b0 b1 i4 le_rfl⟩
        · exact eye t (by omega) (by omega) hk
    exact fun t ht => this t (by omega)
  have short : ∀ t ≥ A, t ≤ B → |(aimsAt r α c t l).1| < 2 / 5 := by
    intro t ht htB
    by_contra hh
    obtain ⟨t', c1, c2, c3, c4⟩ := arrive hδ hr h5 h2 (fun u hu => P.fr u (by omega)) l (epochs_earlier htB hB')
    obtain ⟨σ, hσ, hs⟩ := side_ex (aimsAt r α c t l).1
    rw [abs_side hσ hs] at hh
    exact hD t' (by omega) (by omega) (.inr ⟨σ, hσ, by rw [c3]; exact not_lt.1 hh, by rw [c4]; exact not_lt.1 hh⟩)
  have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
  have f := epochs_falls (i := l) hd0 (X := fun t => (placesAt r α c t l).2 + (1 / 2 - |(placesAt r α c t l).1|) - (ρ - 9 / 20))
    (Y := fun t => (aimsAt r α c t l).2 + (1 / 2 - |(aimsAt r α c t l).1|) - (ρ - 9 / 20)) N hB
    (fun t ht htB => by
      obtain ⟨i1, i3, i4⟩ := way t ht (by omega)
      rcases robot_eye hδ hr h5 h2 (P.fr t (by omega)) l with ⟨β, b0, b1, k, k'⟩ | hk
      · refine ⟨by simp only [k']; exact le_rfl, ?_⟩
        show (placesAt r α c (t + 1) l).2 + (1 / 2 - |(placesAt r α c (t + 1) l).1|) - (ρ - 9 / 20) ≤ _
        rw [k, part_fst, part_snd, abs_mix i3 b0 b1]
        exact le_trans (le_of_eq (by ring)) (part_le_max b0 b1)
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        obtain ⟨⟨j1, -, j4⟩, -⟩ := brk t (by omega) (by omega) hk
        show (aimsAt r α c (t + 1) l).2 + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) - (ρ - 9 / 20) ≤
          (aimsAt r α c t l).2 + (1 / 2 - |(aimsAt r α c t l).1|) - (ρ - 9 / 20)
        rw [hk.2.1]; linarith)
    (fun t ht htB => ⟨fun hk => (brk t (by omega) (by omega) (look_sign hδ hr h5 h2 (P.fr t (by omega)) hk)).2 (short (t + 1) (by omega) (by omega)),
      fun hk => by simp only [completes_aims hk]⟩)
  have b1 : max ((placesAt r α c A l).2 + (1 / 2 - |(placesAt r α c A l).1|) - (ρ - 9 / 20))
      ((aimsAt r α c A l).2 + (1 / 2 - |(aimsAt r α c A l).1|) - (ρ - 9 / 20)) - N * min (δ / α) (1 / 10) ≤ 0 := by
    have hL := (P.lead A (by omega) (by omega)).top
    rw [sub_nonpos]
    refine (max_le ?_ ?_).trans hN <;>
      linarith [hL.1, hL.2, abs_nonneg (placesAt r α c A l).1, abs_nonneg (aimsAt r α c A l).1]
  rw [max_eq_left b1] at f
  have f1 := (le_max_left _ _).trans f
  have f2 := (le_max_right _ _).trans f
  have s1 := short B AB le_rfl
  have s3 := (way B AB BC).2.2
  exact hD B (by omega) (by omega) (.inl ⟨by linarith, by linarith⟩)

/-- **No stretch of `2 N + 4` epochs is without a class change.** -/
theorem stretch (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ a) (hbT : b < T) (hZ : ∀ t ≥ a, t ≤ b → Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)))
    (hR : ∀ f, 3 ≤ |(geo ho hn w.1.col hle).u f| → ∀ t ≥ a, t ≤ b → hts l (placesAt r α c t) f = hts l (placesAt r α c a) f)
    (hD : ∀ t ≥ a, t ≤ b → ¬ Dark ρ (placesAt r α c t l) (aimsAt r α c t l))
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + (N + (1 + N)) + (1 + 1)) a b) :
    change (geo ho hn w.1.col hle) Z (hts l (placesAt r α c a)) < change (geo ho hn w.1.col hle) Z (hts l (placesAt r α c b)) := by
  by_contra hno
  push Not at hno
  have ab := epochs_le hT
  have hC : ∀ t ≥ a, t ≤ b → ∀ f, cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) f =
      cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c a)) f := fun t ht htb f =>
    change_same (P.falls hδ hr h2 h1 ht (by omega)) (fun f hf => hR f hf t ht htb)
      ((change_mono (P.falls hδ hr h2 (by omega) htb hbT.le)).trans hno) f
  obtain ⟨M, hM, hT⟩ := epochs_add _ hT
  have aM := epochs_le hM
  have Mb := epochs_le hT
  by_cases hS : ∃ t₀, a ≤ t₀ ∧ t₀ ≤ M ∧
      (geo ho hn w.1.col hle).Sees (hts l (placesAt r α c t₀)) (placesAt r α c t₀ l) (aimsAt r α c t₀ l) Z
  · obtain ⟨t₀, h3, h4, hS⟩ := hS
    refine P.good_ends hδ hr h2 (h1.trans h3) hbT.le (fun t ht => hZ t (by omega)) (fun t ht => ?_) (epochs_earlier h4 hT)
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hS
    | succ t ht ih =>
      exact fun hh => P.sees_next hδ hr h2 (by omega) (by omega) (hZ t (by omega) (by omega))
        (fun f => (hC (t + 1) (by omega) hh f).trans (hC t (by omega) (by omega) f).symm) (ih (by omega))
  · push Not at hS
    exact P.bad_ends hδ hr h2 h1 (by omega) (fun t ht hh => hZ t ht (by omega)) (fun t ht hh => hC t ht (by omega)) hS
      (fun t ht hh => hD t ht (by omega)) hN hM

/-- **The first phase without a far call lasts at most `13 (2 N + 4)` epochs after the first one**, up to a leader out of reach. -/
theorem changes (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {B : ℕ} (hbT : b < T) (hZ : ∀ t ≥ B, t ≤ b → Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t))) (hsB : r.EpochsBetween 1 s B)
    (hD : ∀ t ≥ s, t ≤ b → ¬ Dark ρ (placesAt r α c t l) (aimsAt r α c t l))
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) : ∀ (k a : ℕ), B ≤ a →
      r.EpochsBetween (k * (1 + (N + (1 + N)) + (1 + 1))) a b →
      change (geo ho hn w.1.col hle) Z (hts l (placesAt r α c a)) + k ≤ change (geo ho hn w.1.col hle) Z (hts l (placesAt r α c b)) := by
  have sB := epochs_le hsB
  intro k
  induction k with
  | zero =>
    intro a ha hT
    exact change_mono (P.falls hδ hr h2 (by omega) (epochs_le hT) hbT.le)
  | succ k ih =>
    intro a ha hT
    rw [Nat.succ_mul, Nat.add_comm] at hT
    obtain ⟨M, hM, hT⟩ := epochs_add _ hT
    have aM := epochs_le hM
    have Mb := epochs_le hT
    have i1 := ih M (by omega) hT
    have := P.stretch hδ hr h2 (by omega : s ≤ a) (by omega) (fun t ht hh => hZ t (by omega) (by omega)) (fun f hf t ht hh => ?_)
      (fun t ht hh => hD t (by omega) (by omega)) hN hM
    · omega
    · rw [P.far_rest hδ hr h2 hsB f hf t (by omega) (by omega), P.far_rest hδ hr h2 hsB f hf a ha (by omega)]

end Phase

/-! ## The results -/

/-- **From a dropped row the start is over in time**, for odd `n ≥ 7`: within `1021` times `epochs` epochs the start is over near the row, or a
view of the final phase occurs. -/
theorem dropped_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (hT : r.EpochsBetween (1021 * epochs δ w.1) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ (SevenSideEnds.Done r α c ρ u ∨ FinX w.1.col (placesAt r α c u)) := by
  by_contra hno
  push Not at hno
  obtain ⟨hE, hN⟩ := SevenRowRest.budget hδ hFr.1 (by omega) hsp
  obtain ⟨e, l, hle, hP⟩ := phase_of hδ hr ho hn h2 hFr hD
  set N := 30 * epochs δ w.1 with hNd
  have hT := epochs_fewer (a' := 1 + (13 * (1 + (N + (1 + N)) + (1 + 1)) + (1 + (1 + (N + (1 + (1 + (1 + N + N))))) + 93 * epochs δ w.1))) hT
    (by omega)
  obtain ⟨B, hB, hT⟩ := epochs_add 1 hT
  obtain ⟨C, hC, hT⟩ := epochs_add _ hT
  obtain ⟨D, hCD, hT⟩ := epochs_add _ hT
  have sB := epochs_le hB
  have BC := epochs_le hC
  have DT := epochs_le hT
  have CD : C < D := by
    obtain ⟨u, ⟨h1, h3⟩, h4⟩ := (epochs_fewer hCD (by omega : 1 ≤ _) : r.EpochsBetween 1 C D)
    obtain ⟨a, b, c1, c3, c4, -⟩ := h3 l
    have h4 : u ≤ D := h4
    omega
  have nofar : ∀ t, s ≤ t → t ≤ D → ¬ FarCall r α c ρ t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht htD hF
      obtain ⟨hO, -⟩ := hP t (fun u h1 h3 => hno u h1 (by omega)) fun u h1 h3 => ih u h3 h1 (by omega)
      obtain ⟨u, h1, h3, h4⟩ := far_call_ends hδ hr ho hn h2 hFr hD ht hO hF hsp (epochs_earlier htD hT)
      exact h4.elim (hno u (by omega) h3).1 (hno u (by omega) h3).2
  have P := (hP D (fun u h1 h3 => hno u h1 (by omega)) fun t h1 h3 => nofar t h1 h3.le).2 (nofar D (by omega) le_rfl)
  obtain ⟨Z, hZ⟩ := P.top_ex hδ hr h2 hB
  have := P.changes hδ hr h2 CD (fun t ht hh => hZ t ht (by omega)) hB
    (fun t ht hh h => P.dark_ends hδ hr h2 ht h hN (epochs_earlier hh hCD)) hN 13 B le_rfl hC
  have := change_le (G := geo ho hn w.1.col hle) (Z := Z) (X := hts l (placesAt r α c C))
  omega

/-! ## The number of returns after the first epoch -/

namespace Phase

variable {ho : Odd w.1.n} {hn : 7 ≤ w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} {hle : ((e l : ℕ) : ℝ) = half w.1.n}

/-- **The leader is in a good state under `Z`**: in a service, or on its way home with all followers at `Z`. -/
def Fine (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n}
    {l : Fin w.1.n} (hle : ((e l : ℕ) : ℝ) = half w.1.n) (t : ℕ) : Prop :=
  (geo ho hn w.1.col hle).Sees (hts l (placesAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) Z ∨
  (∀ f, hts l (placesAt r α c t) f = Z) ∧ Way Z (placesAt r α c t l) ∧ Way Z (aimsAt r α c t l) ∧
    0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1

theorem way_part {p z : ℝ × ℝ} (h : Way Z p) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : z = partWay p (0, Z) β) : Way Z z ∧ 0 ≤ p.1 * z.1 := by
  have e1 : z.1 = (1 - β) * p.1 := by rw [hz, part_fst]; ring
  have e2 : z.2 = Z + (1 - β) * (|p.1| / 4) := by rw [hz, part_snd, h.1]; ring
  have e3 : |z.1| = (1 - β) * |p.1| := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
  refine ⟨⟨by rw [e2, e3]; ring, ?_⟩, ?_⟩
  · rw [e3]; nlinarith [mul_nonneg b0 (abs_nonneg p.1), h.2]
  · rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg p.1)]

/-- After a look with a good view the leader is in a good state. -/
theorem fine_look (P : Phase r α c ρ ho hn hle s T) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ t) (h3 : t ≤ T) (hZ : Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t))) (hk : Eye r α c t l)
    (hV : SevenSideEnds.Views w.1.col (placesAt r α c t) l) : Fine r α c Z ho hn hle (t + 1) := by
  obtain ⟨hc, hl⟩ := P.cells t h1
  obtain ⟨k1, -, -, Q, σ, z, -, hQ, hs, hTo⟩ := hk
  unfold Fine
  rw [k1]
  rcases hV with hH | ⟨a, haK, hS⟩
  · obtain ⟨H, β, a1, -, a3, a4, ⟨b0, b1⟩, a5, -⟩ := look_home ho (by omega) hc hl (P.wait t h1 h3) hQ hs hTo hH
    obtain ⟨-, g, -, hg⟩ := hZ
    obtain rfl : H = Z := (a1 g).symm.trans hg
    have hW : Way H (placesAt r α c t l) := ⟨a4, a3.le⟩
    obtain ⟨c1, c3⟩ := way_part hW b0 b1 a5
    exact .inr ⟨a1, hW, c1, c3⟩
  · obtain ⟨Ξ, hS⟩ := lead_sees ho hn hle hc h2 w.2.2.2 hl (P.fine t h1 h3).2 haK hS hQ hs hTo
    obtain rfl := snd_top hS.snd (P.high h1 h3) (P.lead t h1 h3).top.1 hZ
    exact .inl hS

/-- A leader that looks in a good state has a good view. -/
theorem fine_views (P : Phase r α c ρ ho hn hle s T) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (h1 : s ≤ t)
    (h : Fine r α c Z ho hn hle t) : SevenSideEnds.Views w.1.col (placesAt r α c t) l := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨hc, hl⟩ := P.cells t h1
  rcases h with h | ⟨hX, ⟨w1, w3⟩, -, -⟩
  · exact fit_views ho hn hle hc h2 w.2.2.2 hl (sees_fit h)
  · by_cases h0 : (placesAt r α c t l).1 = 0
    · exact fit_views ho hn hle hc h2 w.2.2.2 hl (sees_fit (sees_home hX h0 (by rw [w1, h0, abs_zero]; ring)))
    · refine .inl ⟨Z, (homeAt_iff (image_places _)).2 ⟨fun f hf => ?_, fun b l' hl' => ?_, 0, l, hl, h0⟩⟩
      · rw [add_zero]; exact hX ⟨f, (inner_ne ho h5 hc hl).1 hf⟩
      · obtain rfl := (base_odd ho).1 hl'.1
        rw [lead_one h5 hc hl' hl, offs_mid, add_zero]
        exact ⟨⟨abs_nonneg _, w3⟩, w1⟩

/-- **While no follower changes its class, the leader stays in a good state**, for one event. -/
theorem fine_next (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h1 : s ≤ t) (h3 : t < T) (hZ : Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)))
    (hC : ∀ f, cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c (t + 1))) f = cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) f)
    (h : Fine r α c Z ho hn hle t) : Fine r α c Z ho hn hle (t + 1) := by
  rcases robot_eye hδ hr (by omega) h2 (P.fr t h1) l with ⟨β, b0, b1, k, k'⟩ | hk
  swap
  · exact P.fine_look h2 h1 h3.le hZ hk (P.fine_views h2 h1 h)
  rcases h with h | ⟨hX, w1, w3, w4⟩
  · exact .inl (P.sees_next hδ hr h2 h1 h3 hZ hC h)
  · have e3 : |(placesAt r α c (t + 1) l).1| = |(placesAt r α c t l).1| + β * (|(aimsAt r α c t l).1| - |(placesAt r α c t l).1|) := by
      rw [k, part_fst, abs_mix w4 b0 b1]
    refine .inr ⟨fun f => ?_, ⟨?_, ?_⟩, by rw [k']; exact w3, ?_⟩
    · have c1 : cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) f = 0 := by unfold cls; rw [ite_eq_left (hX f).ge]
      have c3 := (hC f).trans c1
      rcases cls_eq (G := geo ho hn w.1.col hle) ((P.fall hδ hr h2 h1 h3.le f).trans (hX f).le) with h | h | h | h
      · exact h.1
      all_goals exact absurd c3 (by omega)
    · rw [e3, k, part_snd, w1.1, w3.1]; ring
    · rw [e3]; exact mix_high b0 b1 w1.2 w3.2
    · rw [k', k, part_fst]; exact (side_mix w4 b0 b1).1

/-- **What a break after a good look uses up**, after the first epoch: a follower at distance 1 or 2 has changed its class. -/
theorem break_changes (P : Phase r α c ρ ho hn hle s T) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {B : ℕ} (hsB : r.EpochsBetween 1 s B) (hZ : ∀ t ≥ B, t ≤ T → Top (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)))
    (ha : B ≤ a) (hab : a < b) (hbT : b ≤ T) (hla : r.Looks a l)
    (hVa : SevenSideEnds.Views w.1.col (placesAt r α c a) l) (hVb : ¬ SevenSideEnds.Views w.1.col (placesAt r α c b) l) :
    change (geo ho hn w.1.col hle) Z (hts l (placesAt r α c a)) < change (geo ho hn w.1.col hle) Z (hts l (placesAt r α c b)) := by
  have h5 : 5 ≤ w.1.n := by omega
  have sB := epochs_le hsB
  by_contra hno
  push Not at hno
  have hC : ∀ t ≥ a, t ≤ b → ∀ f, cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c t)) f =
      cls (geo ho hn w.1.col hle) Z (hts l (placesAt r α c a)) f := fun t ht htb f =>
    change_same (P.falls hδ hr h2 (by omega) ht (by omega))
      (fun f hf => (P.far_rest hδ hr h2 hsB f hf t (by omega) (by omega)).trans (P.far_rest hδ hr h2 hsB f hf a ha (by omega)).symm)
      ((change_mono (P.falls hδ hr h2 (by omega) htb hbT)).trans hno) f
  have key : ∀ t ≥ a + 1, t ≤ b → Fine r α c Z ho hn hle t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => P.fine_look h2 (by omega) (by omega) (hZ a ha (by omega)) (look_sign hδ hr h5 h2 (P.fr a (by omega)) hla) hVa
    | succ t ht ih =>
      exact fun hh => P.fine_next hδ hr h2 (by omega) (by omega) (hZ t (by omega) (by omega))
        (fun f => (hC (t + 1) (by omega) hh f).trans (hC t (by omega) (by omega) f).symm) (ih (by omega))
  exact hVb (P.fine_views h2 (by omega) (key b hab le_rfl))

end Phase

/-- **After the first epoch the leader breaks at most 12 times after a good look**, for odd `n ≥ 7`, as long as the start is not over near the
row, no view of the final phase occurs and no follower at distance 3 or more is called.  `f i` are looks with a good view, `g i` later times
without one, for `i < k`. -/
theorem returns_le (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s)
    (hno : ∀ t, s ≤ t → t ≤ T → ¬ SevenSideEnds.Done r α c ρ t ∧ ¬ FinX w.1.col (placesAt r α c t))
    (hF : ∀ t, s ≤ t → t ≤ T → ¬ FarCall r α c ρ t) {B : ℕ} (hB : r.EpochsBetween 1 s B) {l : Fin w.1.n} (hl : Leads (placesAt r α c s) 0 l)
    {k : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < k, B ≤ f i ∧ f i < g i ∧ g i ≤ T ∧ r.Looks (f i) l ∧
      SevenSideEnds.Views w.1.col (placesAt r α c (f i)) l ∧ ¬ SevenSideEnds.Views w.1.col (placesAt r α c (g i)) l)
    (hg : ∀ i, i + 1 < k → g i ≤ f (i + 1)) : k ≤ 12 := by
  obtain ⟨e, l', hle, hP⟩ := phase_of hδ hr ho hn h2 hFr hD
  have sB := epochs_le hB
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · omega
  have sT : s ≤ T := by have := hf 0 k0; omega
  have P := (hP T hno fun t h1 h3 => hF t h1 h3.le).2 (hF T sT le_rfl)
  obtain rfl := lead_one (by omega) (P.cells s le_rfl).1 hl (P.cells s le_rfl).2
  obtain ⟨Z, hZ⟩ := P.top_ex hδ hr h2 hB
  have key : ∀ i < k, i + 1 ≤ change (geo ho hn w.1.col hle) Z (hts l (placesAt r α c (g i))) := by
    have one : ∀ i < k, change (geo ho hn w.1.col hle) Z (hts l (placesAt r α c (f i))) <
        change (geo ho hn w.1.col hle) Z (hts l (placesAt r α c (g i))) := fun i hi => by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hf i hi
      exact P.break_changes hδ hr h2 hB hZ a1 a2 a3 a4 a5 a6
    intro i
    induction i with
    | zero => intro hi; have := one 0 hi; omega
    | succ i ih =>
      intro hi
      have i1 := ih (by omega)
      have i3 := one (i + 1) hi
      obtain ⟨a1, a2, a3, -⟩ := hf i (by omega)
      obtain ⟨b1, b2, b3, -⟩ := hf (i + 1) hi
      have := change_mono (G := geo ho hn w.1.col hle) (Z := Z) (P.falls hδ hr h2 (by omega : s ≤ g i) (hg i hi) (by omega : f (i + 1) ≤ T))
      omega
  have := key (k - 1) (by omega)
  have := change_le (G := geo ho hn w.1.col hle) (Z := Z) (X := hts l (placesAt r α c (g (k - 1))))
  omega

end runs
end SevenFirstPhase

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
