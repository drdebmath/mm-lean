module

public import MobilityMatters.Survey.Separation.Async.SevenCalledBack

@[expose] public section

/-!
# The called followers come back, and `Rests` returns (our revised program, seventh revision)

Hub task 7277, items 2 and 3, and item 1 with the bound `R₀` from the state at `s`, after task 7268.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  It continues `SevenCalledBack.lean`, which found
a good view of every leader under an assumed bound on the heights.

## Results (even `n`, at least two colours, `Full` teams)

At a time `s` the followers are near the rows of `Ξ`, places and targets (`Close`), and the leaders, places and targets, are at most `R₀`
from the height `Ξ`; their columns and old targets are free, so followers may be called to wrong rows after `s`.

* `Rows.heights` (item 1): while the start is open, every follower stays between the lowest row less `1/4` and its own row plus `1/4`, and all
  heights stay within `R₀ + 3 κ + 3` of `Ξ` (`κ` colours).  The bound `hR` of `good_or_over` is therefore not a hypothesis any more.
* `Rows.good_from`: from any `s' ≥ s`, every leader has a good view within `2 N + 3` epochs, with `N` fixed by `R₀`, `κ`, `δ / α`.
* `good_place` (item 2): in sound places every follower is back at its row, within `1/4`, a far one exactly.
* `rests_or_over` (items 2, 3): `2 (2 N + 3) + 1` epochs after `s`, `Rests` holds and lasts as long as the start is open; or the start is over.

## Why

A signal sends a follower down only, so the called ones stay below their rows.  After the first good view of both leaders nobody is
called to a wrong row (`old_calls`).  One epoch later every target is from a *Look* after that (`Tame`), so it is near the own row as soon
as the place is.  The next good view shows all places at their rows, and `rests_again` applies there.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| Items (1), (2), (3) as above | proved here |
| `Full` teams, `IsFrame`, `Close` at `s` (places and targets), `R₀` from the state at `s` | hypotheses, by name |
| That a run reaches such an `s`; a bound of `R₀` by the frame alone; odd `n`; teams that are not `Full` | not treated |

A search came first (exact arithmetic, five runs of 30 CPU seconds, planted starts, small `n`, so the teams there are not `Full`): no
follower was sent above its row by more than `1/4`, and no leader out of the range; 997 good views had no follower off its row; 626 runs
had a wrong call, and all of these ended within 8 epochs; 4270 starts were dropped.  The control, the homecomings of #7160, was found
73 times in 1410 runs.  Planted starts say nothing about late times of a run from a frame; the theorems do not use the search.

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

namespace SevenHeightReach

open Settle (Cells le_mix mix_le)
open SevenSpan (plc tgt)
open SevenReturns (Stay offs_mix offs_end sign_sq offs_half offs_out)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_snd Looking)
open SevenMixed (Turn Snd Duo)
open SevenCalls (Even)
open SevenRowGroups (colOf Fol Far Ex Close Shows Rests fol_iff at_col sig_shift col_inj shows_gate)
open SevenRowCalm (Full Anchored AtRow Wrong anchored anch_home anch_own anch_pattern anch_xi old_calls rests_again)
open SevenCalledBack (after duo_of)
open SevenRayReturns (looking)

/-! ## One *Look* of a follower, wherever it is -/

section grid

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ Ξ p q T β : ℝ} {i l f : Fin n}
  {Q : GridView m} {s : ℝ × ℝ}

/-- The heights that the follower `f` can have: not below the lowest row less `1/4`, and at most `1/4` above its own row; a far
follower is never above its row. -/
def Under (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (f : Fin n) (h : ℝ) : Prop :=
  row Ξ (palette col).card - 1 / 4 ≤ h ∧ h ≤ rowOf col Ξ f + 1 / 4 ∧ (Far e col f → h ≤ rowOf col Ξ f)

/-- The destinations `T` of a follower at the height `p`: it stays; or it is called down by a leader, to the row of the rank `k`; or it
takes itself for a robot of rank `k` whose row is near, and goes to this row or `1/4` beside it. -/
def Dest (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) (f : Fin n) (p T : ℝ) : Prop :=
  T = p ∨
  (∃ b l k, Leads x b l ∧ Own b (colOf e f) ∧ 1 ≤ k ∧ k ≤ (palette col).card ∧
    x l = sig n (palette col).card b Ξ (colOf e f) k ∧ T = row Ξ k ∧ T ≤ p) ∨
  ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ |p - row Ξ k| ≤ 1 / 4 ∧ |T - row Ξ k| ≤ 1 / 4 ∧
    (Far e col f → k = rk (palette col) (col f) → T = row Ξ k ∨ T = p)

/-- **One *Look* of a follower at any height**, with four followers on their rows in each half. -/
theorem foll_dest (hn : 5 ≤ n) (hc : Cells x e) (hA : Anchored e col Ξ x) (hi : Fol e i) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    Dest e col Ξ x i (x i).2 (s.2 + (x i).2) := by
  have hv := view_pts hQ
  have hu : Inner n (x i).1 := (fol_iff hn hc).1 hi
  have eu := at_col hn hc hi
  have stay : s = ((x i).1, 0) → Dest e col Ξ x i (x i).2 (s.2 + (x i).2) := fun h => .inl (by rw [h]; exact zero_add _)
  have hrow : ∀ {X : ℝ} {k : ℕ}, X = Ξ - (x i).2 → row X k + (x i).2 = row Ξ k := fun {X k} h => by
    rw [h]; unfold row; ring
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact absurd ((homeAt_iff hv).1 h) (anch_home hn hc hA _)
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  swap
  · exact absurd hu h
  rcases hs with ⟨hg, ht⟩ | ⟨-, h⟩
  swap
  · exact stay h
  obtain ⟨S, hV, hS⟩ := shows_gate hQ hg
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨c, hcS, -⟩ := hV.all j
    exact (hS.1 b hb _ hcS hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hqQ, hnq, X, k, ⟨hs1, k1, k2, ho, -, hgood⟩, hk0, -, h⟩ | ⟨-, h⟩⟩ |
    ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, c, hcK, X, hRd, hRp⟩ | ⟨-, h⟩⟩⟩
  · -- a signal
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hqQ
    have hl : Leads x b l := ⟨hb, wide_of_near hnq⟩
    have eX : X = Ξ - (x i).2 := anch_own hn hc hA hb fun g hgi hg h1 h2 =>
      hgood _ (hQ.mem hgi) h1 h2 fun h => hgi (by
        have h : (x g).1 = (x i).1 := (Prod.mk.inj h).1
        rw [at_col hn hc hg, eu] at h
        exact col_inj h)
    have ho : Own b (x i).1 := ho
    have hs1 : ((x l).1, (x l).2 - (x i).2) = sig n (palette col).card b X (x i).1 k := hs1
    rw [eu] at ho hs1
    rw [eX, sig_shift] at hs1
    have hxl : x l = sig n (palette col).card b Ξ (colOf e i) k :=
      Prod.ext (Prod.mk.inj hs1).1 (by
        have h : (x l).2 - (x i).2 = (sig n (palette col).card b Ξ (colOf e i) k).2 - (x i).2 := congrArg Prod.snd hs1
        linarith)
    have e1 : s.2 + (x i).2 = row Ξ k := by rw [h]; exact hrow eX
    refine .inr (.inl ⟨b, l, k, hl, ho, k1, k2, hxl, e1, ?_⟩)
    rw [h]; show row X k + (x i).2 ≤ (x i).2; linarith
  · exact stay h
  · exact stay h
  · -- the final phase
    have eX := anch_pattern hn hc hA (fun g hgi => Finset.mem_insert_of_mem (hQ.mem hgi)) hRd.1
    have h1 := (hRd.1.1.2.1 _ (Finset.mem_insert_self _ _) hu.foll).1
    have h1 : |0 - row X (rk (palette col) c)| ≤ 1 / 4 := h1
    have hr := hrow (k := rk (palette col) c) eX
    have near : |(x i).2 - row Ξ (rk (palette col) c)| ≤ 1 / 4 := by
      rw [← hr]
      have : (x i).2 - (row X (rk (palette col) c) + (x i).2) = 0 - row X (rk (palette col) c) := by ring
      rw [this]; exact h1
    have far : Far e col i → c = col i → ¬ ∃ b, Needs n (palette col) (insert (((x i).1, 0), c) Q) X (x i).1 c b := by
      rintro ⟨-, hF⟩ rfl ⟨b, hb, hcl, -⟩
      obtain ⟨g, hg, hgc, hlt⟩ := hF b hb
      have hgi : g ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have h1 : |(x i).1 - b| ≤ |(x g).1 - b| :=
        hcl _ (Finset.mem_insert_of_mem (hQ.mem hgi)) ((fol_iff hn hc).1 hg).foll hgc
      rw [eu, at_col hn hc hg] at h1
      exact absurd hlt (not_lt.2 h1)
    have same : rk (palette col) c = rk (palette col) (col i) → c = col i := fun h => rk_inj hcK (mem_palette col i) h
    have fin : |s.2 + (x i).2 - row Ξ (rk (palette col) c)| ≤ 1 / 4 →
        (Far e col i → c = col i → s.2 + (x i).2 = row Ξ (rk (palette col) c)) → Dest e col Ξ x i (x i).2 (s.2 + (x i).2) := fun a b =>
      .inr (.inr ⟨_, rk_pos hcK, rk_le _ _, near, a, fun hF hk => .inl (b hF (same hk))⟩)
    rcases hRp with ⟨-, h⟩ | ⟨-, ⟨⟨hN, -⟩, ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩
    · exact stay h
    · refine fin ?_ fun hF hk => absurd hN (far hF hk)
      rw [h, abs_le]
      simp only
      constructor <;> linarith
    · refine fin ?_ fun hF hk => absurd hN (far hF hk)
      rw [h, abs_le]
      simp only
      constructor <;> linarith
    · exact stay h
    · have e1 : s.2 + (x i).2 = row Ξ (rk (palette col) c) := by rw [h]; exact hr
      exact fin (by rw [e1, sub_self, abs_zero]; norm_num) fun _ _ => e1
  · exact stay h

theorem row_anti {k k' : ℕ} (h : k ≤ k') : row Ξ k' ≤ row Ξ k := by
  have : (k : ℝ) ≤ k' := by exact_mod_cast h
  unfold row; linarith

theorem row_lt {k k' : ℕ} (h : k < k') : row Ξ k' + 1 ≤ row Ξ k := by
  have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
  unfold row; linarith

/-- Rows that are nearer than `1` are the same. -/
theorem row_near {k k' : ℕ} (h1 : row Ξ k < row Ξ k' + 1) (h2 : row Ξ k' < row Ξ k + 1) : k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · linarith [row_lt (Ξ := Ξ) h]
  · exact h
  · linarith [row_lt (Ξ := Ξ) h]

theorem Under.mix (h1 : Under e col Ξ f p) (h2 : Under e col Ξ f q) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Under e col Ξ f (p + β * (q - p)) :=
  ⟨le_mix b0 b1 h1.1 h2.1, mix_le b0 b1 h1.2.1 h2.2.1, fun hF => mix_le b0 b1 (h1.2.2 hF) (h2.2.2 hF)⟩

/-- **A follower is never sent above its own row**, but for `1/4` in the final phase: signals go down only. -/
theorem Under.dest (h : Under e col Ξ f p) (hT : Dest e col Ξ x f p T) : Under e col Ξ f T := by
  obtain ⟨h1, h2, h3⟩ := h
  have er : rowOf col Ξ f = row Ξ (rk (palette col) (col f)) := rfl
  rcases hT with rfl | ⟨-, -, k, -, -, k1, k2, -, rfl, h4⟩ | ⟨k, k1, k2, h4, h5, h6⟩
  · exact ⟨h1, h2, h3⟩
  · have hk : rk (palette col) (col f) ≤ k := by
      by_contra hk
      have := row_lt (Ξ := Ξ) (not_le.1 hk)
      linarith
    have := row_anti (Ξ := Ξ) hk
    have := row_anti (Ξ := Ξ) k2
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  · have h4 := abs_le.1 h4
    have h5 := abs_le.1 h5
    have a1 := row_anti (Ξ := Ξ) k2
    rcases lt_trichotomy (rk (palette col) (col f)) k with hk | hk | hk
    · have := row_lt (Ξ := Ξ) hk
      exact ⟨by linarith, by linarith, fun _ => by linarith⟩
    · refine ⟨by linarith, by rw [er, hk]; linarith, fun hF => ?_⟩
      rcases h6 hF hk.symm with h | h
      · rw [h, er, hk]
      · rw [h]; exact h3 hF
    · have := row_lt (Ξ := Ξ) hk
      linarith

/-- **What the place `p` and the target `q` of a follower satisfy after a *Look* without a wrong call**: it goes down to its own row at
most; or it stays; or both are near one row, and a far follower near its own row goes up to it at most. -/
def Tame (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (f : Fin n) (p q : ℝ) : Prop :=
  (rowOf col Ξ f ≤ q ∧ q ≤ p) ∨ p = q ∨
    ∃ k : ℕ, |p - row Ξ k| ≤ 1 / 4 ∧ |q - row Ξ k| ≤ 1 / 4 ∧
      (Far e col f → k = rk (palette col) (col f) → p ≤ q ∧ q ≤ rowOf col Ξ f)

theorem mix_near {a z ρ : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : |a - ρ| ≤ 1 / 4) (h2 : |z - ρ| ≤ 1 / 4) :
    |a + β * (z - a) - ρ| ≤ 1 / 4 := by
  rw [abs_le] at h1 h2 ⊢
  have a1 := le_mix (r := ρ - 1 / 4) b0 b1 (by linarith [h1.1] : ρ - 1 / 4 ≤ a) (by linarith [h2.1] : ρ - 1 / 4 ≤ z)
  have a2 := mix_le (r := ρ + 1 / 4) b0 b1 (by linarith [h1.2] : a ≤ ρ + 1 / 4) (by linarith [h2.2] : z ≤ ρ + 1 / 4)
  constructor <;> linarith

theorem Tame.move (h : Tame e col Ξ f p q) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Tame e col Ξ f (p + β * (q - p)) q := by
  rcases h with ⟨h1, h2⟩ | rfl | ⟨k, h1, h2, h3⟩
  · exact .inl ⟨h1, le_mix b0 b1 h2 le_rfl⟩
  · exact .inr (.inl (by ring))
  · exact .inr (.inr ⟨k, mix_near b0 b1 h1 h2, h2, fun hF hk => ⟨mix_le b0 b1 (h3 hF hk).1 le_rfl, (h3 hF hk).2⟩⟩)

/-- A *Look* gives this if the follower is not called to a wrong row. -/
theorem Tame.look (h : Under e col Ξ f p) (hf : Fol e f) (hT : Dest e col Ξ x f p T)
    (hno : ∀ b l, Leads x b l → ¬ Wrong e col b Ξ f (x l)) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Tame e col Ξ f p (p + β * (T - p)) := by
  rcases hT with rfl | ⟨b, l, k, hl, ho, k1, k2, h1, rfl, h4⟩ | ⟨k, -, -, h4, h5, h6⟩
  · exact .inr (.inl (by ring))
  · have hk : k = rk (palette col) (col f) := by
      by_contra hk
      exact hno b l hl ⟨hf, ho, k, k1, k2, hk, h1⟩
    have er : rowOf col Ξ f = row Ξ k := by rw [hk]; rfl
    exact .inl ⟨le_mix b0 b1 (by rw [er]; exact h4) (by rw [er]), mix_le b0 b1 le_rfl h4⟩
  · refine .inr (.inr ⟨k, h4, mix_near b0 b1 h4 h5, fun hF hk => ?_⟩)
    rcases h6 hF hk with h' | h'
    · have h7 : p ≤ T := by rw [h', hk]; exact h.2.2 hF
      exact ⟨le_mix b0 b1 le_rfl h7, mix_le b0 b1 (h.2.2 hF) (by rw [h', hk]; exact le_rfl)⟩
    · rw [h', sub_self, mul_zero, add_zero]
      exact ⟨le_rfl, h.2.2 hF⟩

/-- If the place is near the own row then so is the target. -/
theorem Tame.at_row (h : Tame e col Ξ f (x f).2 (y f).2) (hx : AtRow e col Ξ x f) : AtRow e col Ξ y f := by
  obtain ⟨h1, h2⟩ := hx
  have h1 := abs_le.1 h1
  have er : rowOf col Ξ f = row Ξ (rk (palette col) (col f)) := rfl
  rcases h with ⟨h3, h4⟩ | h3 | ⟨k, h3, h4, h5⟩
  · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hF => le_antisymm (h4.trans (h2 hF).le) h3⟩
  · unfold AtRow; rw [← h3]; exact ⟨abs_le.2 h1, h2⟩
  · have h3 := abs_le.1 h3
    have hk : k = rk (palette col) (col f) := row_near (Ξ := Ξ) (by rw [← er]; linarith) (by rw [← er]; linarith)
    refine ⟨by rw [er, ← hk]; exact h4, fun hF => ?_⟩
    obtain ⟨a, b⟩ := h5 hF hk
    exact le_antisymm b ((h2 hF).ge.trans a)

/-- **In sound places every follower is back at its row**, if none has been sent above its row. -/
theorem good_place (hn : 5 ≤ n) (hc : Cells x e) (hA : Anchored e col Ξ x) (hS : Snd col x i) (hf : Fol e f) (hfi : f ≠ i)
    (hi : ¬ Fol e i) (hU : Under e col Ξ f (x f).2) : AtRow e col Ξ x f := by
  obtain ⟨a, -, hS⟩ := hS
  have hV : Shows col x i 0 (Finset.univ.image fun j => (x j, if j = i then a else col j)) := by
    refine ⟨fun q hq => ?_, fun j => ⟨if j = i then a else col j, ?_, fun _ hj => ite_eq_right hj⟩⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, Prod.ext rfl (sub_zero _).symm, fun _ hj => ite_eq_right hj⟩
    · rw [sub_zero]; exact Finset.mem_image_of_mem (fun j => (x j, if j = i then a else col j)) (Finset.mem_univ j)
  have mem : ∀ g, g ≠ i → (x g, col g) ∈ Finset.univ.image fun j => (x j, if j = i then a else col j) := fun g hg =>
    Finset.mem_image.2 ⟨g, Finset.mem_univ _, by rw [ite_eq_right hg]⟩
  have fo : ∀ g, Fol e g → Foll n (x g).1 := fun g hg => ((fol_iff hn hc).1 hg).foll
  have er : rowOf col Ξ f = row Ξ (rk (palette col) (col f)) := rfl
  have top : rowOf col Ξ f ≤ Ξ - 3 / 2 := by
    have : (1 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := by exact_mod_cast rk_pos (mem_palette col f)
    rw [er]; unfold row; linarith
  obtain ⟨u1, u2, u3⟩ := hU
  obtain ⟨-, X, hX⟩ := hS
  obtain rfl : X = Ξ := by rw [anch_xi hn hc hA hV hX, sub_zero]
  rcases hX with ⟨-, h, -⟩ | ⟨h, -⟩
  · rcases h _ (mem f hfi) (fo f hf) with (h | h) | ⟨b, -, -, ⟨h1, -⟩, -⟩
    · have h : (x f).2 = X := h
      linarith
    · have h : (x f).2 = rowOf col X f := h
      exact ⟨by rw [h, sub_self, abs_zero]; norm_num, fun _ => h⟩
    · have h1 : rowOf col X f < (x f).2 := h1
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hF => absurd (u3 hF) (not_le.2 h1)⟩
  · obtain ⟨h1, h2⟩ := h _ (mem f hfi) (fo f hf)
    have h1 : |(x f).2 - rowOf col X f| ≤ 1 / 4 := h1
    refine ⟨h1, fun hF => ?_⟩
    by_contra hne
    obtain ⟨-, ⟨b, l, -, -, -, hb, hcl, -⟩, -⟩ := h2 (sub_ne_zero.2 hne)
    obtain ⟨g, hg, hgc, hlt⟩ := hF.2 b hb
    have hgi : g ≠ i := fun h => hi (h ▸ hg)
    have h3 : |(x f).1 - b| ≤ |(x g).1 - b| := hcl _ (mem g hgi) (fo g hg) hgc
    rw [at_col hn hc hf, at_col hn hc hg] at h3
    exact absurd hlt (not_lt.2 h3)

end grid

/-! ## The run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {b' Ξ R₀ : ℝ}
  {l' : Fin w.1.n}

/-- The setting: `Full` teams, the followers near the rows of `Ξ` at time `s`, places and targets, and the start open up to `T`. -/
structure Rows (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (s T : ℕ) : Prop where
  even : Even r α c e
  frame : IsFrame w.1.n α c (Finset.univ.image w.1.start)
  full : SevenRowCalm.Full e w.1.col
  opened : ∀ t ≤ T, ¬ Over r α c t
  place : Close e w.1.col Ξ (placesAt r α c s)
  aim : Close e w.1.col Ξ (aimsAt r α c s)

theorem Rows.sub {s T T' : ℕ} (H : Rows r α c e Ξ s T) (h : T' ≤ T) : Rows r α c e Ξ s T' :=
  ⟨H.even, H.frame, H.full, fun t ht => H.opened t (ht.trans h), H.place, H.aim⟩

theorem Rows.noWait {s T : ℕ} (H : Rows r α c e Ξ s T) {t : ℕ} (ht : t ≤ T) : ¬ ∃ h, WaitX (placesAt r α c t) h :=
  SevenRowGroups.no_wait H.even.pos H.even.adm H.even.n5 H.even.two H.frame H.opened ht

/-- What `old_calls` says here: the reading is fixed, and a leader that has had a good view calls nobody to a wrong row. -/
theorem Rows.fixed {s T : ℕ} (H : Rows r α c e Ξ s T) : ∀ t, s ≤ t → t ≤ T → Anchored e w.1.col Ξ (placesAt r α c t) ∧
    ∀ b l u f, Leads (placesAt r α c t) b l → s ≤ u → u < t → Looking r α c u l → Sees r α c u l →
      ¬ Wrong e w.1.col b Ξ f (placesAt r α c t l) := by
  obtain ⟨C, hC, hrun⟩ := old_calls H.even H.frame H.full H.opened H.place H.aim
  refine fun t t1 t2 => ⟨anchored H.full (C := fun f => f ∈ C) (fun b hb => ?_) fun f hf hx => ((hrun t t1 t2).1 f hf hx).1,
    fun b l u f hl u1 u2 h1 h2 hW => ?_⟩
  · have k : (Finset.univ.filter fun f => Own b (colOf e f) ∧ f ∈ C).card ≤ 3 := by
      refine (Finset.card_le_card fun f hf => ?_).trans (hC b hb)
      have := (Finset.mem_filter.1 hf).2
      exact Finset.mem_filter.2 ⟨this.2, this.1⟩
    convert k
  · exact hW.loud H.even.n5 H.even.even hl.1 ((hrun t t1 t2).2.2.2 b l u hl u1 u2 h1 h2).start

/-- The heights of all robots, places and targets; `R₀` bounds the leaders at the start. -/
def Bounded (e : Fin w.1.n ≃ Fin w.1.n) (Ξ R₀ : ℝ) (x y : Fin w.1.n → ℝ × ℝ) : Prop :=
  (∀ f, Fol e f → Under e w.1.col Ξ f (x f).2 ∧ Under e w.1.col Ξ f (y f).2) ∧
  ∀ b l, Leads x b l →
    (Ξ - R₀ - 3 * (palette w.1.col).card - 3 ≤ (x l).2 ∧ (x l).2 ≤ Ξ + R₀ + (palette w.1.col).card + 1 / 2) ∧
    Ξ - R₀ - 3 * (palette w.1.col).card - 3 ≤ (y l).2 ∧ (y l).2 ≤ Ξ + R₀ + (palette w.1.col).card + 1 / 2

theorem under_close {x : Fin w.1.n → ℝ × ℝ} (h : Close e w.1.col Ξ x) {f : Fin w.1.n} (hf : Fol e f) : Under e w.1.col Ξ f (x f).2 := by
  have h1 := abs_le.1 (h.near f hf)
  have h2 : row Ξ (palette w.1.col).card ≤ rowOf w.1.col Ξ f := row_anti (rk_le _ _)
  exact ⟨by linarith, by linarith, fun hF => (h.far f hF).le⟩

/-- The heights of a follower, in numbers. -/
theorem Under.num {f : Fin w.1.n} {h : ℝ} (hU : Under e w.1.col Ξ f h) : Ξ - (palette w.1.col).card - 3 / 4 ≤ h ∧ h ≤ Ξ - 5 / 4 := by
  obtain ⟨h1, h2, -⟩ := hU
  have h3 : (1 : ℝ) ≤ (rk (palette w.1.col) (w.1.col f) : ℕ) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have h4 : rowOf w.1.col Ξ f = Ξ - ((rk (palette w.1.col) (w.1.col f) : ℕ) + 1 / 2) := rfl
  unfold row at h1
  constructor <;> linarith

/-- **The heights stay bounded**, with a number from the state at `s`. -/
theorem Rows.heights {s T : ℕ} (H : Rows r α c e Ξ s T) (hR : 0 ≤ R₀)
    (h1 : ∀ b l, Leads (placesAt r α c s) b l → |(placesAt r α c s l).2 - Ξ| ≤ R₀ ∧ |(aimsAt r α c s l).2 - Ξ| ≤ R₀) :
    ∀ t, s ≤ t → t ≤ T → Bounded e Ξ R₀ (placesAt r α c t) (aimsAt r α c t) := by
  have D := H.even
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    refine fun _ => ⟨fun f hf => ⟨under_close H.place hf, under_close H.aim hf⟩, fun b l hl => ?_⟩
    obtain ⟨a, b⟩ := h1 b l hl
    have a := abs_le.1 a
    have b := abs_le.1 b
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  | succ t ht ih =>
    intro ht1
    obtain ⟨k1, k2⟩ := ih (by omega)
    have hA := (H.fixed t ht (by omega)).1
    refine ⟨fun f hf => ?_, fun b l hl => ?_⟩
    · obtain ⟨a1, a2⟩ := k1 f hf
      rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
      · rw [e1, e2, part_snd]; exact ⟨a1.mix a2 b0 b1, a2⟩
      · rw [e1, hz, part_snd]
        exact ⟨a1, a1.mix (a1.dest (foll_dest D.n5 (D.cells t) hA hf (H.noWait (by omega)) hQ hd)) b0 b1⟩
    · have hlt : Leads (placesAt r α c t) b l := D.lead t hl
      obtain ⟨a1, a2⟩ := k2 b l hlt
      rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
      · rw [e1, e2, part_snd]
        exact ⟨⟨le_mix b0 b1 a1.1 a2.1, mix_le b0 b1 a1.2 a2.2⟩, a2⟩
      · rw [e1]
        refine ⟨a1, ?_⟩
        have key := SevenSpan.look_leader D.n5 (D.cells t) (lo := Ξ - R₀ - (palette w.1.col).card - 1) (hi := Ξ + R₀)
          ⟨Q, σ, β, d, hQ, hd, b0, b1, hz⟩ hlt (fun f hf => by
            have := (k1 f ((fol_iff D.n5 (D.cells t)).2 hf)).1.num
            exact ⟨by linarith, by linarith⟩) fun b l hl => by
            have := (k2 b l hl).1
            exact ⟨by linarith, by linarith⟩
        exact ⟨by linarith [key.1], by linarith [key.2]⟩

/-- The bound for all robots. -/
theorem Bounded.all {x y : Fin w.1.n → ℝ × ℝ} (h : Bounded e Ξ R₀ x y) (hn : 5 ≤ w.1.n) (hc : Cells x e) (hR : 0 ≤ R₀)
    (i : Fin w.1.n) : |(x i).2 - Ξ| ≤ R₀ + 3 * (palette w.1.col).card + 3 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases SevenSpan.lead_or x i with hi | ⟨b, hl⟩
  · have := (h.1 i ((fol_iff hn hc).2 hi)).1.num
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have := (h.2 b i hl).1
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Every leader has a good view within `2 N + 3` epochs from any later time `s`**, while the start is open: `good_or_over` with the rows at
`s₀`, and the bound on the heights proved, not assumed. -/
theorem Rows.good_from {s₀ s T N : ℕ} (H : Rows r α c e Ξ s₀ T) (hR₀ : 0 ≤ R₀)
    (h3 : ∀ b l, Leads (placesAt r α c s₀) b l → |(placesAt r α c s₀ l).2 - Ξ| ≤ R₀ ∧ |(aimsAt r α c s₀ l).2 - Ξ| ≤ R₀)
    (hN₀ : 2 * R₀ + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α)) (ha : s₀ ≤ s)
    (hE : r.EpochsBetween (2 * N + 3) s T) (hl₀ : Leads (placesAt r α c s₀) b' l') :
    ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l' ∧ Sees r α c t l' := by
  by_contra hno
  have D := H.even
  have hF := H.full
  have hOv := H.opened
  have hl : Leads (placesAt r α c s) b' l' := D.lead s hl₀
  obtain ⟨R, eR⟩ : ∃ R, R = R₀ + 3 * ((palette w.1.col).card : ℝ) + 3 := ⟨_, rfl⟩
  have hR : ∀ t, s ≤ t → t ≤ T → ∀ i, |(placesAt r α c t i).2 - Ξ| ≤ R := fun t t1 t2 i => by
    rw [eR]; exact (H.heights hR₀ h3 t (ha.trans t1) t2).all D.n5 (D.cells t) hR₀ i
  have hN : 2 * R + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by rw [eR]; linarith
  have hE : r.EpochsBetween (N + (N + 2) + 1) s T := by
    have h : N + (N + 2) + 1 = 2 * N + 3 := by omega
    rw [h]; exact hE
  obtain ⟨b, l, DD⟩ := duo_of D hl
  have hn := D.n5
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h := fun t ht =>
    SevenRowGroups.no_wait D.pos D.adm D.n5 D.two H.frame hOv ht
  obtain ⟨C, hC, hrun⟩ := old_calls D H.frame hF hOv H.place H.aim
  have hH : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H := fun t t1 t2 ⟨X, hH⟩ =>
    anch_home hn (D.cells t) (H.fixed t (ha.trans t1) t2).1 X hH
  have hB : ∀ t, s ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' :=
    fun t t1 t2 hlk => ⟨hH t t1 t2.le, fun h => hno ⟨t, t1, t2, hlk, SevenMixed.Duo.sees_iff.2 (.inr h)⟩⟩
  -- the standing follower
  obtain ⟨g, hgF, hgC⟩ : ∃ g, Far e w.1.col g ∧ g ∉ C := by
    obtain ⟨k, -, -, h6, -⟩ := hF b' hl.1
    by_contra hx
    have : (Finset.univ.filter fun f => Ex e w.1.col b' f ∧ w.1.col f = k).card ≤ 3 := by
      refine (Finset.card_le_card fun f hf => ?_).trans (hC b' hl.1)
      have h := (Finset.mem_filter.1 hf).2.1
      exact Finset.mem_filter.2 ⟨by_contra fun hfC => hx ⟨f, h.1, hfC⟩, h.2⟩
    omega
  have hgI : ∀ t, Inner w.1.n (plc r α c t g).1 := fun t => (fol_iff hn (D.cells t)).1 hgF.1
  have hgV : ∀ t, s ≤ t → t ≤ T → (plc r α c t g).2 = rowOf w.1.col Ξ g := fun t t1 t2 =>
    ((hrun t (ha.trans t1) t2).1 g hgF.1 hgC).1.2 hgF
  -- the epochs
  obtain ⟨u₀, E₀, hE⟩ := hE
  obtain ⟨u₁, H₁, u₂, E₂, u₃, E₃, H₃⟩ := epochs_add N hE
  obtain ⟨a, d, sa, ad, du, hla, -⟩ := E₀.2 l'
  have g1 := epochs_le H₁
  have g2 : u₁ ≤ u₂ := epochs_le (a := 1) ⟨u₂, E₂, le_rfl⟩
  have g3 : u₂ ≤ u₃ := epochs_le (a := 1) ⟨u₃, E₃, le_rfl⟩
  have g4 := epochs_le H₃
  have hR' : ∀ t, s ≤ t → t ≤ T → ∀ i, Ξ - R ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ Ξ + R := fun t t1 t2 i => by
    have : -R ≤ (plc r α c t i).2 - Ξ ∧ (plc r α c t i).2 - Ξ ≤ R := abs_le.1 (hR t t1 t2 i)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR s le_rfl (by omega) l')
  have hρ := DD.step_pos
  have low := SevenCalledBack.Duo.bad_out DD hB hW (hgI s) hgV sa hla (by omega) H₁ (by omega) (by
    have k1 := (hR' u₀ (by omega) (by omega) l').2
    have k2 := (hR' s le_rfl (by omega) g).1
    rw [hgV s le_rfl (by omega)] at k2
    linarith)
  have low' : ∀ t, u₁ ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 ∨
      (plc r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1 := fun t t1 t2 => by
    rw [hgV t (by omega) t2]; exact low t t1 t2
  have hS : ∀ t, u₁ ≤ t → t ≤ T → ∀ i, ¬ Snd w.1.col (plc r α c t) i := fun t t1 t2 i =>
    SevenCalledBack.Duo.none_good DD (hgI t) (low' t t1 t2) i
  have stop : ∀ f, Fol e f → ∀ t, u₂ ≤ t → t ≤ T → tgt r α c t f = plc r α c t f ∧ plc r α c t f = plc r α c u₂ f :=
    fun f hf => SevenCalledBack.Duo.foll_stop DD hW low' (hgI u₁) ((fol_iff hn (D.cells u₁)).1 hf) E₂ (by omega)
  -- the lowest follower
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f) (fun f => (plc r α c u₂ f).2)
    ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgF.1⟩⟩
  have hg₀F := (Finset.mem_filter.1 hg₀).2
  have hat : ∀ t, u₂ ≤ t → t ≤ T → ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = (plc r α c u₂ g₀).2 :=
    fun t t1 t2 => ⟨g₀, (fol_iff hn (D.cells t)).1 hg₀F, by rw [(stop g₀ hg₀F t t1 t2).2]⟩
  have hlo : ∀ t, u₂ ≤ t → t ≤ T → ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c u₂ g₀).2 ≤ (plc r α c t f).2 :=
    fun t t1 t2 f hf => by
      have hf' := (fol_iff hn (D.cells t)).2 hf
      rw [(stop f hf' t t1 t2).2]
      exact hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf'⟩)
  have hWl := (hR' u₂ (by omega) (by omega) g₀).1
  have hM : 0 ≤ 2 * R + 2 * ((palette w.1.col).card : ℝ) + 2 := by linarith
  have w1 := SevenCalledBack.Duo.leader_waits DD hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l') hat hlo
    E₃ H₃ hM (by linarith [(hR' u₃ (by omega) g4 l').2]) (by linarith)
  have w2 := SevenCalledBack.Duo.leader_waits DD.symm hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l) hat hlo
    E₃ H₃ hM (by linarith [(hR' u₃ (by omega) g4 l).2]) (by linarith)
  have foll : ∀ f, Inner w.1.n (plc r α c T f).1 →
      (plc r α c u₂ g₀).2 ≤ (plc r α c T f).2 ∧ (plc r α c u₂ g₀).2 ≤ (tgt r α c T f).2 := fun f hf => by
    have k1 := hlo T (by omega) le_rfl f hf
    refine ⟨k1, ?_⟩
    rw [(stop f ((fol_iff hn (D.cells T)).2 hf) T (by omega) le_rfl).1]; exact k1
  refine hOv T le_rfl (.inr (.inl fun β j hj => ?_))
  rcases DD.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨w2.1.1, w2.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w2.1.2], by linarith [(foll f hf).2, w2.1.2]⟩⟩
  · exact ⟨⟨w1.1.1, w1.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w1.1.2], by linarith [(foll f hf).2, w1.1.2]⟩⟩

/-- **A follower is tame one epoch after nobody is called wrongly any more**, and stays so. -/
theorem Rows.tame {s u v T : ℕ} (H : Rows r α c e Ξ s T)
    (hB : ∀ t, s ≤ t → t ≤ T → Bounded e Ξ R₀ (placesAt r α c t) (aimsAt r α c t)) (hsu : s ≤ u)
    (hno : ∀ t, u ≤ t → t ≤ T → ∀ b l f, Leads (placesAt r α c t) b l → ¬ Wrong e w.1.col b Ξ f (placesAt r α c t l))
    (hE : r.Epoch u v) (hv : v ≤ T) {f : Fin w.1.n} (hf : Fol e f) :
    ∀ t, v ≤ t → t ≤ T → Tame e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2 := by
  have D := H.even
  have look : ∀ t, u ≤ t → t < T → Looking r α c t f → Tame e w.1.col Ξ f (placesAt r α c (t + 1) f).2 (aimsAt r α c (t + 1) f).2 := by
    rintro t t1 t2 ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
    rw [e1, hz, part_snd]
    have hA := (H.fixed t (by omega) t2.le).1
    exact Tame.look ((hB t (by omega) t2.le).1 f hf).1 hf (foll_dest D.n5 (D.cells t) hA hf (H.noWait t2.le) hQ hd)
      (fun b l hl => hno t t1 t2.le b l f hl) b0 b1
  have step : ∀ t, u ≤ t → t < T → Tame e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2 →
      Tame e w.1.col Ξ f (placesAt r α c (t + 1) f).2 (aimsAt r α c (t + 1) f).2 := fun t t1 t2 h => by
    rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | hl
    · rw [e1, e2, part_snd]; exact h.move b0 b1
    · exact look t t1 t2 hl
  have h0 := after (P := fun t => Tame e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2) hE f fun t t1 t2 h =>
    h.elim (step t t1 (by omega)) fun h => look t t1 (by omega) (looking D h)
  have huv : u ≤ v := epochs_le (a := 1) ⟨v, hE, le_rfl⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h0
  | succ t ht ih => exact fun h => step t (by omega) (by omega) (ih (by omega))

/-- **Items (2) and (3): the called followers come back, and `Rests` holds from then on, or the start is over.**  The followers are
near the rows of `Ξ` at time `s`, places and targets; the leaders are anywhere up to `R₀` from `Ξ`, with any old targets up to `R₀` from it.
`T₁` is `2 (2 N + 3) + 1` epochs after `s`.  As long as the start is open (up to any `T ≥ T₁`), from `T₁` on every follower is within
`1/4` of its row, a far one on it, places and targets, and the leaders are calm. -/
theorem rests_or_over (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    {s T₁ T N : ℕ} (h1 : Close e w.1.col Ξ (placesAt r α c s)) (h2 : Close e w.1.col Ξ (aimsAt r α c s)) (hR : 0 ≤ R₀)
    (h3 : ∀ b l, Leads (placesAt r α c s) b l → |(placesAt r α c s l).2 - Ξ| ≤ R₀ ∧ |(aimsAt r α c s l).2 - Ξ| ≤ R₀)
    (hN : 2 * R₀ + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween ((2 * N + 3) + ((2 * N + 3) + 1)) s T₁) (hT : T₁ ≤ T) :
    (∃ t ≤ T, Over r α c t) ∨ ∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t := by
  by_cases hOv : ∃ t ≤ T, Over r α c t
  · exact .inl hOv
  refine .inr ?_
  have H : Rows r α c e Ξ s T := ⟨D, hFr, hF, fun t h h' => hOv ⟨t, h, h'⟩, h1, h2⟩
  have hn := D.n5
  obtain ⟨u, E₁, v, E₂, E₃⟩ := epochs_add (2 * N + 3) hE
  have g1 := epochs_le E₁
  have g2 : u ≤ v := epochs_le (a := 1) ⟨v, E₂, le_rfl⟩
  have g3 := epochs_le E₃
  have hB := H.heights hR h3
  -- a good view of every leader in each of the two stretches
  have good : ∀ {a d : ℕ}, s ≤ a → d ≤ T → r.EpochsBetween (2 * N + 3) a d → ∀ b l, Leads (placesAt r α c s) b l →
      ∃ t, a ≤ t ∧ t < d ∧ r.Looks t l ∧ Sees r α c t l := fun ha hd hE b l hl => (H.sub hd).good_from hR h3 hN ha hE hl
  have hno : ∀ t, u ≤ t → t ≤ T → ∀ b l f, Leads (placesAt r α c t) b l → ¬ Wrong e w.1.col b Ξ f (placesAt r α c t l) :=
    fun t t1 t2 b l f hl => by
      obtain ⟨t', a1, a2, a3, a4⟩ := good le_rfl (by omega) E₁ b l (D.lead s hl)
      exact (H.fixed t (by omega) t2).2 b l t' f hl a1 (by omega) (looking D a3) a4
  -- the second good view
  obtain ⟨b, hb⟩ := exists_base w.1.n
  obtain ⟨l, hl⟩ := SevenColumnReturns.lead_at hn (D.cells s) hb
  obtain ⟨t₀, a1, a2, -, a4⟩ := good (by omega) hT E₃ b l hl
  have hA := (H.fixed t₀ (by omega) (by omega)).1
  have hS : Snd w.1.col (placesAt r α c t₀) l :=
    (SevenMixed.Duo.sees_iff.1 a4).resolve_left fun ⟨X, hX⟩ => anch_home hn (D.cells t₀) hA X hX
  have hlF : ¬ Fol e l := fun h => (fol_iff hn (D.cells s)).1 h b hb hl.2
  have pl : ∀ f, Fol e f → AtRow e w.1.col Ξ (placesAt r α c t₀) f := fun f hf =>
    good_place hn (D.cells t₀) hA hS hf (fun h => hlF (h ▸ hf)) hlF ((hB t₀ (by omega) (by omega)).1 f hf).1
  obtain ⟨C, -, hC⟩ := rests_again D hFr hF H.opened h1 h2
  intro t t1 t2
  refine hC t₀ (by omega) (by omega) (fun b l hl => ?_) (fun f _ hf => ⟨pl f hf, ?_⟩) t (by omega) t2
  · obtain ⟨t', b1, b2, b3, b4⟩ := good le_rfl (by omega) E₁ b l (D.lead s hl)
    exact ⟨t', b1, by omega, looking D b3, b4⟩
  · exact (H.tame hB g1 hno E₂ (by omega) hf t₀ a1 (by omega)).at_row (pl f hf)

end runs

end SevenHeightReach

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
