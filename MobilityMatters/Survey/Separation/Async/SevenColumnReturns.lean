module

public import MobilityMatters.Survey.Separation.Async.SevenRayReturns

@[expose] public section

/-!
# Seventh revision for `separation/async`: returns with the leader on its base column, the other leader free

Hub task 7220.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SpacedReturns` and `SlowReturns` are neither proved nor refuted here.**  `SevenRayReturns.later_on_column` says that all
returns from number `n + 2` on find the leader exactly on its base column, if the followers rest on the rows of one `Ξ`.  Here
those returns are counted under the same hypotheses: at most `2 (n + 2)`.  So all returns together are at most `3 n + 6`.

| source | Lean | status |
|---|---|---|
| ours, S3 repaired, on pp. 187-189 | `SevenSlowReturns.SpacedReturns`, `SevenSlowReturns.SlowReturns` | STATED ONLY, **OPEN** |
| ours: in a good view every leader is at a spot: on the ray of a follower or at stated heights of its base column | `SevenColumnReturns.spot_of_sound` | PROVED; `OnRows`, `TwoOwn`, even `n`, one leader at its base column |
| ours: if every leader is at a spot, the places are sound | `SevenColumnReturns.sound_of_spot` | PROVED; `OnRows`, even `n` |
| ours: the spots of a leader are `n + 2` traps; each is left only once | `SevenColumnReturns.regions`, `SevenColumnReturns.trap_block` | PROVED; even `n` |
| ours: if every colour has a follower, no return follows a break that the leader began on its base column | `SevenColumnReturns.full_once` | PROVED; the run hypotheses below |
| ours: at most `2 (n + 2)` returns find the leader on its base column | `SevenColumnReturns.column_returns` | PROVED; the same |
| ours: at most `3 n + 6` returns in all | `SevenColumnReturns.all_returns`, `SevenColumnReturns.slow_all_returns` | PROVED; the same |
| ours: at most `K (3 n + 6)` returns, if `Ξ` changes and followers are off their rows only between `K` groups of returns | `SevenColumnReturns.stretch_returns` | PROVED; `OnRows` only between good views of one group; no bound on `K` is proved |

**Hypotheses of the run theorems.**  `0 < δ`; an admitted run; `5 ≤ n`; two colours; even `n`; the frame of the start
(`IsFrame`).  `OnRows`: from the first good view to the last one every follower is on the row of its colour under one common
`Ξ`.  `TwoOwn`: two followers of the own half of the leader have different colours.  **Nothing is asked of the other leader.**
No open statement is used: not `Span`, `FewReturns`, `PhiDrops`, `RowOver`, `StartLength`, `StartEnds`.  `OnRows`, `TwoOwn` and
even `n` are gaps of our proof, not restrictions of the paper.  The constants come from the counting below; nothing is said
about whether they are sharp.

## Why

1. Between the first and the last of these good views the leader `l` stays on its base column, between the lowest row and `Ξ`:
   who goes out or below the lowest row does not come back.
2. If every colour has a follower, a leader on its base column in a bad view goes out, or below the lowest row, and is lost.
   Then there is at most one return.
3. If some colour has no follower, `l` can guess it, and its own place is never the fault.  So the view of `l` is bad exactly
   when the other leader `j` is not at a spot.  Between two returns `j` leaves its spot and comes to a spot again.
4. The spots of `j` lie in `n + 2` convex sets: one for each follower, two for the base column.  A target of a new *Look* never
   leads back into a set that `j` left.  Only the target that `j` has at the first good view can be old, and on that straight
   way a convex set is also left only once.  So each set is met at most once before and once after the first *Look* of `j`.

**No search was run for this file**, though the brief asks for one first: the count was found by hand and is proved.

## What is left (a flat list)

1. Even `n`: a bound on the number `K` of groups in `stretch_returns`, that is, how often a follower leaves its row (served, or
   giving a last signal) or `Ξ` changes between two returns.  Without it `OnRows` is weakened, not dropped.
2. A half whose followers have one colour (`TwoOwn` fails).
3. Odd `n`.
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

namespace SevenColumnReturns

open Settle (Cells le_mix mix_le)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Toward)
open SevenReturns (offs_end offs_mix offs_inj sign_sq offs_half unsound_goes)
open SevenRayReturns (OnRows TwoOwn arm arm_pos sig_up xi_eq rk_ne no_home rows_signal rows_right rows_xi rows_some in_sight
  rows_reading Past past_of past_out kept_past offs_home)

/-! ## The spots of a leader -/

section spots

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ ρ b b' Ξ : ℝ} {i j l f g g' : Fin n}
  {Q : GridView m} {s z p : ℝ × ℝ} {q : Fin m}

/-- The lowest row. -/
def bot (col : Fin n → Fin m) (Ξ : ℝ) : ℝ := row Ξ (palette col).card

/-- `f` is a follower of the half of `b`, told from its column. -/
def Fol (e : Fin n ≃ Fin n) (b : ℝ) (f : Fin n) : Prop :=
  ¬ Base n (((e f : Fin n) : ℕ) - half n) ∧ Own b (((e f : Fin n) : ℕ) - half n)

/-- No follower has the colour `q`. -/
def Lacks (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (q : Fin m) : Prop :=
  ∀ f, ¬ Base n (((e f : Fin n) : ℕ) - half n) → col f ≠ q

/-- On the ray from `(b, Ξ)` in the direction `o` outside and `d` below, not at its start and not beyond its end. -/
def Seg (b Ξ o d : ℝ) (p : ℝ × ℝ) : Prop := ∃ s, 0 < s ∧ s ≤ 1 ∧ offs b p.1 = s * o ∧ Ξ - p.2 = s * d

/-- **The spots of a leader of the colour `q`** under `Ξ`, if all followers are on their rows: on the ray of a follower of its
half; at `(b, Ξ)`; on its row; or, if no follower has its colour, on its base column from the lowest row to `Ξ`. -/
def Spot (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (q : Fin m) (p : ℝ × ℝ) : Prop :=
  (∃ f, Fol e b f ∧ Seg b Ξ (arm e col b f).1 (arm e col b f).2 p) ∨
  (offs b p.1 = 0 ∧ (p.2 = Ξ ∨ (¬ Lacks e col q ∧ p.2 = row Ξ (rk (palette col) q)) ∨
    (Lacks e col q ∧ bot col Ξ ≤ p.2 ∧ p.2 ≤ Ξ)))

theorem base_ne (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) : b ≠ 0 := by
  have hr5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  rcases (base_even hodd).1 hb with rfl | rfl <;> rw [hh] <;> intro h <;> linarith

theorem fol_iff (hn : 5 ≤ n) (hc : Cells x e) : Fol e b f ↔ Inner n (x f).1 ∧ Own b (x f).1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h := (Settle.inner_iff hn hc).2 h1
    exact ⟨h, by rw [Settle.inner_at hn hc h]; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Settle.inner_iff hn hc).1 h1, by rw [← Settle.inner_at hn hc h1]; exact h2⟩

theorem bot_le : bot col Ξ ≤ Ξ := by
  have : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  show Ξ - (((palette col).card : ℝ) + 1 / 2) ≤ Ξ
  linarith

theorem row_mem (q : Fin m) : bot col Ξ ≤ row Ξ (rk (palette col) q) ∧ row Ξ (rk (palette col) q) ≤ Ξ := by
  have h1 : ((rk (palette col) q : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le (palette col) q
  have h2 : (0 : ℝ) ≤ (rk (palette col) q : ℕ) := Nat.cast_nonneg _
  constructor
  · show Ξ - (((palette col).card : ℝ) + 1 / 2) ≤ Ξ - (((rk (palette col) q : ℕ) : ℝ) + 1 / 2)
    linarith
  · show Ξ - (((rk (palette col) q : ℕ) : ℝ) + 1 / 2) ≤ Ξ
    linarith

/-- A signal point is inside, less than `1/3` from the base, and below `Ξ`. -/
theorem arm_in (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hb : Base n b) (hf : Fol e b f) :
    -(1 / 3) < (arm e col b f).1 ∧ (arm e col b f).1 < 0 ∧ 0 < (arm e col b f).2 := by
  have hf' := (fol_iff hn hc).1 hf
  have hu := Settle.inner_at hn hc hf'.1
  refine ⟨?_, ?_, arm_pos hn hc hb hf'.1 hf'.2⟩ <;>
  · obtain ⟨a, s, ha, ha2, hs, hv⟩ := col_offset hb ⟨(e f : ℕ), (e f).isLt, hu⟩ hf'.2 hf'.1.foll
    have hb0 := base_ne hn hodd hb
    have hsb : Real.sign b * s = -1 := by
      have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have hh : half n = ((n : ℝ) - 1) / 2 := rfl
      have h1 : (0 : ℝ) ≤ ((e f : Fin n) : ℕ) := Nat.cast_nonneg _
      have h2 : (((e f : Fin n) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e f).isLt
      have h3 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      rw [hu] at hv
      rcases (base_even hodd).1 hb with h | h
      · rw [h, Real.sign_of_pos (by rw [hh]; linarith)]
        rcases hs with rfl | rfl
        · rw [h, hh] at hv; linarith
        · norm_num
      · rw [h, Real.sign_of_neg (by rw [hh]; linarith)]
        rcases hs with rfl | rfl
        · norm_num
        · rw [h, hh] at hv; linarith
    unfold arm
    rw [← hu, hv]
    simp only
    rw [sig_eval n _ b 0 _ ha hs, offs_end hb0]
    simp only
    obtain ⟨t0, t1⟩ := theta_mem ha ha2 (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
    have h4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
    have h5 := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
    have h6 := Real.sin_sq_add_cos_sq (theta n (palette col).card a (rk (palette col) (col f)))
    have h7 : Real.cos (theta n (palette col).card a (rk (palette col) (col f))) < 1 := by nlinarith
    have h8 : Real.sign b * (b + s * (Real.cos (theta n (palette col).card a (rk (palette col) (col f))) / 3) - b) =
        -(Real.cos (theta n (palette col).card a (rk (palette col) (col f))) / 3) := by
      linear_combination (Real.cos (theta n (palette col).card a (rk (palette col) (col f))) / 3) * hsb
    rw [h8]
    linarith

/-- A spot is not outside, near the base, and on the base column between the lowest row and `Ξ`. -/
theorem spot_in (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hb : Base n b) (h : Spot e col b Ξ q p) :
    -(1 / 3) < offs b p.1 ∧ offs b p.1 ≤ 0 ∧ (offs b p.1 = 0 → bot col Ξ ≤ p.2 ∧ p.2 ≤ Ξ) := by
  rcases h with ⟨f, hf, s, s0, s1, h1, -⟩ | ⟨h0, h⟩
  · obtain ⟨a1, a2, -⟩ := arm_in (col := col) hn hodd hc hb hf
    have h2 : s * (arm e col b f).1 < 0 := mul_neg_of_pos_of_neg s0 a2
    rw [h1]
    exact ⟨by nlinarith, h2.le, fun h => absurd h h2.ne⟩
  · rw [h0]
    refine ⟨by norm_num, le_rfl, fun _ => ?_⟩
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact ⟨bot_le, le_rfl⟩
    · rw [h]; exact row_mem q
    · exact h

theorem sig_arm (hu : (x f).1 = ((e f : Fin n) : ℕ) - half n) (X : ℝ) :
    offs b (sigOf n (palette col) b X (x f, col f)).1 = (arm e col b f).1 ∧
      (sigOf n (palette col) b X (x f, col f)).2 = X - (arm e col b f).2 := by
  unfold sigOf arm
  simp only
  rw [sig_up, ← hu]
  exact ⟨rfl, by simp only; ring⟩

/-- **In sound places every leader is at a spot**, if the followers are on the rows of `Ξ` and a leader with two colours in its
half is exactly on its base column.  `hue` are the colours of the view: true for the followers. -/
theorem spot_of_sound (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hl : Leads x b l) (h0 : (x l).1 = b)
    (hR : OnRows x col Ξ) (hh : TwoOwn x col b g g') {hue : Fin n → Fin m} (hhue : ∀ f, Inner n (x f).1 → hue f = col f)
    (hS : Sound n (palette col) (Finset.univ.image fun j => (x j, hue j))) (hj : Leads x b' j) :
    Spot e col b' Ξ (hue j) (x j) := by
  have mem : ∀ j, (x j, hue j) ∈ Finset.univ.image fun j => (x j, hue j) := fun j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hb' := base_ne hn hodd hj.1
  obtain ⟨hnear, Ξ', hK⟩ := hS
  have inner : ∀ {f}, Foll n (x f).1 → Inner n (x f).1 := fun {f} hf => (Settle.inner_or hn hc f).resolve_right
    fun ⟨b₁, h1⟩ => hf b₁ h1.1 (hnear b₁ h1.1 _ (mem f) h1.2).1
  obtain ⟨⟨⟨g1, g2⟩, g1', g2'⟩, hne⟩ := id hh
  have hrow : ∀ {f}, Inner n (x f).1 → (x f).2 = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := fun {f} hf => hR f hf
  have eΞ : Ξ' = Ξ := by
    rcases hK with ⟨-, hf, -⟩ | ⟨hf, -⟩
    · have good : ∀ {f}, Inner n (x f).1 → Own b (x f).1 → Good (palette col) Ξ' (x f, col f) := fun {f} hf' ho => by
        have h1 := hf _ (mem f) hf'.foll
        rw [hhue f hf'] at h1
        rcases h1 with h1 | ⟨b₁, hb₁, ho', -, p, hp, hw, hs⟩
        · exact h1
        · exfalso
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
          have e1 := SevenInsideReturns.half_one hn hodd hc hf' hl.1 hb₁ ho ho'
          subst e1
          have e2 := Settle.lead_one hn hc ⟨hb₁, hw⟩ hl
          subst e2
          exact SevenMixed.sig_off hb₁ ⟨(e f : ℕ), (e f).isLt, Settle.inner_at hn hc hf'⟩ ho hf'.foll
            (rk_pos (mem_palette col f)) (rk_le (palette col) (col f)) ((congrArg Prod.fst hs).symm.trans h0)
      exact xi_eq (rk_ne hh) (hrow g1) (hrow g1') (good g1 g2) (good g1' g2')
    · by_contra hcon
      have hoff : ∀ {f}, Inner n (x f).1 → off (palette col) Ξ' (x f, hue f) ≠ 0 := fun {f} hf' h => by
        rw [hhue f hf'] at h
        have h : (x f).2 - (Ξ' - ((rk (palette col) (col f) : ℝ) + 1 / 2)) = 0 := h
        exact hcon (by linarith [hrow hf'])
      have h : hue g' = hue g := ((hf _ (mem g) g1.foll).2 (hoff g1)).1 _ (mem g') g1'.foll (hoff g1')
      rw [hhue g g1, hhue g' g1'] at h
      exact hne h.symm
  subst eΞ
  have base0 : offs b' b' = 0 := by rw [offs_end hb', sub_self, mul_zero]
  have arms : Reach n (palette col) (Finset.univ.image fun j => (x j, hue j)) b' Ξ' (x j) →
      Spot e col b' Ξ' (hue j) (x j) := by
    rintro (h | ⟨p, hp, q1, q2, ⟨s, s0, s1, e1, e2⟩, -⟩)
    · exact .inr ⟨by rw [h]; exact base0, .inl (by rw [h])⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hp
      have hf := inner q1
      simp only [hhue f hf] at e1 e2
      obtain ⟨k1, k2⟩ := sig_arm (b := b') (col := col) (Settle.inner_at hn hc hf) Ξ'
      rcases s0.eq_or_lt with h | s0
      · rw [← h, zero_mul] at e1 e2
        exact .inr ⟨by rw [sub_eq_zero.1 e1]; exact base0, .inl (sub_eq_zero.1 e2)⟩
      · refine .inl ⟨f, (fol_iff hn hc).2 ⟨hf, q2⟩, s, s0, s1, ?_, ?_⟩
        · rw [← k1, offs_end hb', offs_end hb', e1]; ring
        · rw [k2] at e2; linarith
  rcases hK with ⟨-, -, hr⟩ | ⟨-, hr⟩
  · exact arms (hr b' hj.1 _ (mem j) hj.2)
  · rcases hr b' hj.1 _ (mem j) hj.2 with ⟨⟨p, hp, q1, q2⟩, h1, h2⟩ | h | ⟨-, -, -, p, hp, q1, -, ⟨-, -, h⟩, -⟩ |
      ⟨-, h | ⟨h1, h2, h3, h4⟩⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hp
      have hf := inner q1
      refine .inr ⟨?_, .inr (.inl ⟨fun hL => hL f ((Settle.inner_iff hn hc).1 hf) ?_, h2⟩)⟩
      · have h1 : (x j).1 = b' := h1
        rw [h1]; exact base0
      · rw [← hhue f hf]; exact q2
    · have h : x j = (b', Ξ') := h
      exact .inr ⟨by rw [h]; exact base0, .inl (by rw [h])⟩
    · exfalso
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hp
      have hf := inner q1
      have h9 : off (palette col) Ξ' (x f, hue f) = 0 := by
        rw [hhue f hf]
        exact SevenTrueBreaks.off_zero (hR f hf)
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h9 (ne_of_lt h)
      · exact absurd h9 (ne_of_gt h)
    · exact arms h
    · have h2 : (x j).1 = b' := h2
      refine .inr ⟨by rw [h2]; exact base0, .inr (.inr ⟨fun f hf hcf => ?_, h3, h4⟩)⟩
      have hf := (Settle.inner_iff hn hc).2 hf
      exact h1 _ (mem f) hf.foll ((hhue f hf).trans hcf)

/-- **If the followers are on the rows of `Ξ` and every leader is at a spot, then the places are sound.** -/
theorem sound_of_spot (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hR : OnRows x col Ξ) {hue : Fin n → Fin m}
    (hhue : ∀ f, Inner n (x f).1 → hue f = col f) (h : ∀ b' j, Leads x b' j → Spot e col b' Ξ (hue j) (x j)) :
    Sound n (palette col) (Finset.univ.image fun j => (x j, hue j)) := by
  have mem : ∀ j, (x j, hue j) ∈ Finset.univ.image fun j => (x j, hue j) := fun j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hnear : ∀ b₁, Base n b₁ → ∀ p ∈ Finset.univ.image fun j => (x j, hue j), Wide p.1.1 b₁ →
      Near p.1.1 b₁ ∧ ¬ Outside b₁ p.1.1 := by
    intro b₁ hb₁ p hp hw
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    have hb0 := base_ne hn hodd hb₁
    obtain ⟨a1, a2, -⟩ := spot_in hn hodd hc hb₁ (h b₁ k ⟨hb₁, hw⟩)
    constructor
    · show |(x k).1 - b₁| < 1 / 3
      rw [← SevenOver.offs_abs, abs_lt]
      constructor <;> linarith
    · unfold Outside
      rw [ite_eq_right hb0, ← offs_end hb0]
      exact not_lt.2 a2
  have inner : ∀ {f}, Foll n (x f).1 → Inner n (x f).1 := fun {f} hf => (Settle.inner_or hn hc f).resolve_right
    fun ⟨b₁, h1⟩ => hf b₁ h1.1 (hnear b₁ h1.1 _ (mem f) h1.2).1
  have right : ∀ p ∈ Finset.univ.image fun j => (x j, hue j), Foll n p.1.1 → Right (palette col) Ξ p := by
    intro p hp hf
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hp
    have hf := inner hf
    show Right (palette col) Ξ (x f, hue f)
    rw [hhue f hf]
    exact hR f hf
  refine ⟨hnear, Ξ, .inr ⟨fun p hp hf => ?_, fun b₁ hb₁ p hp hw => ?_⟩⟩
  · have h0 := SevenTrueBreaks.off_zero (right p hp hf)
    exact ⟨by rw [h0, abs_zero]; norm_num, fun h => absurd h0 h⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    have hb0 := base_ne hn hodd hb₁
    rcases h b₁ k ⟨hb₁, hw⟩ with ⟨f, hf, s, s0, s1, e1, e2⟩ | ⟨h0, h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩⟩
    · obtain ⟨f1, f2⟩ := (fol_iff hn hc).1 hf
      obtain ⟨k1, k2⟩ := sig_arm (b := b₁) (col := col) (Settle.inner_at hn hc f1) Ξ
      refine .inr (.inr (.inr ⟨right, .inl (.inr ⟨_, mem f, f1.foll, f2, ⟨s, s0.le, s1, ?_, ?_⟩, fun p hp hf _ _ =>
        right p hp hf⟩)⟩))
      · show (x k).1 - b₁ = s * ((sigOf n (palette col) b₁ Ξ (x f, hue f)).1 - b₁)
        rw [hhue f f1]
        rw [← k1, offs_end hb0, offs_end hb0] at e1
        linear_combination Real.sign b₁ * e1 -
          ((x k).1 - b₁ - s * ((sigOf n (palette col) b₁ Ξ (x f, col f)).1 - b₁)) * sign_sq hb0
      · show (x k).2 - Ξ = s * ((sigOf n (palette col) b₁ Ξ (x f, hue f)).2 - Ξ)
        rw [hhue f f1, k2]
        linarith
    · exact .inr (.inl (Prod.ext (SevenOver.offs_zero h0) h1))
    · unfold Lacks at h1
      push Not at h1
      obtain ⟨f, f1, f2⟩ := h1
      have f1 := (Settle.inner_iff hn hc).2 f1
      exact .inl ⟨⟨_, mem f, f1.foll, (hhue f f1).trans f2⟩, SevenOver.offs_zero h0, h2⟩
    · refine .inr (.inr (.inr ⟨right, .inr ⟨fun p hp hf hcp => ?_, SevenOver.offs_zero h0, h2, h3⟩⟩))
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hp
      have f1 := inner hf
      exact h1 f ((Settle.inner_iff hn hc).1 f1) ((hhue f f1).symm.trans hcp)

theorem hue_foll (hi : Leads x b i) (a : Fin m) (f : Fin n) (hf : Inner n (x f).1) : (if f = i then a else col f) = col f :=
  ite_eq_right fun h => by rw [h] at hf; exact hf b hi.1 hi.2

/-- A leader has one base. -/
theorem same_base (hn : 5 ≤ n) (h : Leads x b i) (h' : Leads x b' i) : b = b' := wide_unique hn h.1 h'.1 h.2 h'.2

/-- For even `n` there are only two bases. -/
theorem two_bases (hodd : ¬ Odd n) {b₁ : ℝ} (hb : Base n b) (hb' : Base n b') (hne : b' ≠ b) (h : Base n b₁) :
    b₁ = b ∨ b₁ = b' := by
  rcases (base_even hodd).1 hb with a1 | a1 <;> rcases (base_even hodd).1 hb' with a2 | a2 <;>
    rcases (base_even hodd).1 h with a3 | a3
  · exact .inl (a3.trans a1.symm)
  · exact absurd (a2.trans a1.symm) hne
  · exact .inl (a3.trans a1.symm)
  · exact .inr (a3.trans a2.symm)
  · exact .inr (a3.trans a2.symm)
  · exact .inl (a3.trans a1.symm)
  · exact absurd (a2.trans a1.symm) hne
  · exact .inl (a3.trans a1.symm)

/-! ## One *Look* of a leader -/

/-- **The rule of a leader in a sound view with all followers on the rows of `X`**, and when it does not stay on its base
column. -/
theorem step_sharp {K : Finset (Fin m)} {X u : ℝ} {a : Fin m} (hS : Sound n K (insert ((u, 0), a) Q)) (hb : Base n b)
    (hw : Wide u b) (right : ∀ q ∈ Q, Foll n q.1.1 → Right K X q) (hJ : ∀ X', Join n K Q b u X' → X' = X)
    (hq : ∃ q ∈ Q, Foll n q.1.1) (hs : Three.LeaderStep σ n K Q b u s) :
    s = (u, 0) ∨ (s = (b, X) ∧ (u = b → ¬ Absent n Q b → X ≠ 0 ∧ ∀ k, 1 ≤ k → k ≤ K.card → 0 ≠ row X k)) := by
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb q (Finset.mem_insert_of_mem hq) hw).1
  have own := (hS.1 b hb _ (Finset.mem_insert_self _ _) hw).2
  obtain ⟨reading, legit⟩ := rows_reading right hq
  unfold Three.LeaderStep at hs
  rw [hT] at hs
  rcases hs with ⟨-, h⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨-, ⟨-, X', hj, ht⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, X', hX, ht⟩ |
    ⟨hno, -⟩⟩⟩⟩
  · exact .inl h
  · exfalso
    rcases hB with hB | ⟨l, hlQ, b₁, hb₁, -, hw₁, hB⟩
    · exact own hB
    · exact (hS.1 b₁ hb₁ l (Finset.mem_insert_of_mem hlQ) hw₁).2 hB
  · have e1 := hJ X' hj
    subst e1
    rcases rows_signal right ht with h | h
    · exact .inl h
    · by_cases hu : u = b
      · have h1 : (0 : ℝ) = X' := hj.2.2.2.2 hu
        exact .inl (by rw [h, ← h1, hu])
      · exact .inr ⟨h, fun h => absurd h hu⟩
  · exact .inl h
  · obtain ⟨q, hq, hf, h1⟩ := hX.1.1.1.1
    have h2 := right q hq hf
    unfold Right row at h1 h2
    rw [show X' = X by linarith] at ht
    rcases ht with ⟨h3, h⟩ | ⟨-, ⟨-, k, ⟨q, hq, hf, -, hk⟩, -⟩ | ⟨-, ⟨h3, h⟩ | ⟨-, h⟩⟩⟩
    · exact .inr ⟨h, fun h4 h5 => absurd h3 (not_or.2 ⟨not_not.2 h4, h5⟩)⟩
    · exfalso
      rw [SevenTrueBreaks.off_zero (right q hq hf)] at hk
      rcases hk with ⟨-, h⟩ | ⟨-, h⟩ <;> norm_num at h
    · exact .inr ⟨h, fun _ _ => ⟨h3.1.symm, h3.2⟩⟩
    · exact .inl h
  · exact absurd ⟨_, reading, legit⟩ hno

/-- **In a good view a leader stays or goes towards `(b', Ξ)`**, if it is the leader `l` with two colours in its half, or if
that one is on its base column. -/
theorem column_rule (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hl : Leads x b l) (h0 : i = l ∨ (x l).1 = b)
    (hR : OnRows x col Ξ) (hh : TwoOwn x col b g g') (hi : Leads x b' i) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hG : ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)) :
    s = ((x i).1, 0) ∨ (s = (b', Ξ - (x i).2) ∧ ((x i).1 = b' → ¬ Absent n Q b' →
      Ξ - (x i).2 ≠ 0 ∧ ∀ k, 1 ≤ k → k ≤ (palette col).card → 0 ≠ row (Ξ - (x i).2) k)) := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨-, h, -, ⟨h', -⟩ | ⟨-, hs⟩⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · exact absurd ((homeAt_iff hv).1 hH) (no_home hR hh _)
  · exact absurd hi.2 (h' b' hi.1)
  · exact .inl hs
  · exact absurd hi.2 (h' b' hi.1)
  have e1 := wide_unique hn hb₁ hi.1 hw₁ hi.2
  subst e1
  rcases hs with ⟨⟨a, ha, hS⟩, hs⟩ | ⟨hno, -⟩
  swap
  · exact absurd hG hno
  have hfol : ∃ q ∈ Q, Foll n q.1.1 := by
    have hgi : g ≠ i := fun h => by have := hh.1.1.1; rw [h] at this; exact this b₁ hi.1 hi.2
    exact ⟨_, hQ.mem hgi, hh.1.1.1.foll⟩
  refine step_sharp hS hb₁ hw₁ (rows_right hn hc hR hQ hS) (fun X' hJ => ?_) hfol hs
  by_cases hil : i = l
  · subst hil
    have e2 := same_base hn hi hl
    subst e2
    exact rows_xi hl hR hh hQ hJ.2.1
  · exfalso
    have h0 := h0.resolve_left hil
    obtain ⟨⟨b₂, hb₂, hne, p, hp, hnear, p', hp', k, ⟨e3, k1, k2, ho, hf, -⟩, -, -⟩, -⟩ := hJ
    obtain ⟨k', -, rfl⟩ := (hQ p).1 hp
    obtain ⟨f, -, rfl⟩ := (hQ p').1 hp'
    have hbb : b₁ ≠ b := fun h => by subst h; exact hil (Settle.lead_one hn hc hi hl)
    have e4 := (two_bases hodd hl.1 hb₁ hbb hb₂).resolve_right hne
    subst e4
    have hk' : Leads x b₂ k' := ⟨hb₂, wide_of_near hnear⟩
    have e5 := Settle.lead_one hn hc hk' hl
    subst e5
    have hfi : Inner n (x f).1 := (Settle.inner_or hn hc f).resolve_right fun ⟨b₃, h1⟩ =>
      hf b₃ h1.1 (hS.1 b₃ h1.1 _ (Finset.mem_insert_of_mem hp') h1.2).1
    exact SevenMixed.sig_off hb₂ ⟨(e f : ℕ), (e f).isLt, Settle.inner_at hn hc hfi⟩ ho hf k1 k2
      ((congrArg Prod.fst e3).symm.trans h0)

/-- The view of `i`, seen from its height or from the fixed height. -/
theorem view_iff (hQ : Sight (lower (x i).2 x) col i Q) (a : Fin m) :
    Sound n (palette col) (insert (((x i).1, 0), a) Q) ↔
      Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j)) := by
  rw [Length.sight_insert _ hQ rfl]
  refine ⟨fun hS => ?_, Length.sound_down _⟩
  have h := Length.sound_down (-(x i).2) hS
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rwa [back] at h

theorem no_homeAt (hR : OnRows x col Ξ) (hh : TwoOwn x col b g g') : ¬ ∃ H, HomeAt n (Finset.univ.image x) H :=
  fun ⟨H, hH⟩ => no_home hR hh H (by
    have := (homeAt_iff (n := n) (H := H) (v := 0) (SevenSpan.image_iff x)).1 hH
    rwa [add_zero] at this)

/-- **From the base column a break goes out**, if a follower is more than `3/4` lower. -/
theorem high_out (hn : 5 ≤ n) (hb : b ≠ 0) (hi : Leads x b i) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hH : ∀ H, ¬ HomeX x H)
    (hG : ¬ ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)) (h0 : offs b (x i).1 = 0)
    (hf : Inner n (x f).1) (hlt : (x f).2 + 3 / 4 < (x i).2) : 0 < offs b s.1 := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · exact absurd ((homeAt_iff hv).1 h) (hH _)
  · have := (((waitAt_iff hv).1 hW).1 b i hi).1
    rw [h0] at this; norm_num at this
  · exact absurd hi.2 (h' b hi.1)
  have e1 := wide_unique hn hb₁ hi.1 hw₁ hi.2
  subst e1
  rcases hs with ⟨hG', -⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  · exact absurd hG' hG
  have hfi : f ≠ i := fun h => by rw [h] at hf; exact hf b₁ hi.1 hi.2
  have hwf : w ≤ (x f).2 - (x i).2 := hw _ (inner_tidy (hQ.mem hfi) hf) hf.foll
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  unfold BreakAt at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
  · rw [h0] at h25; norm_num at h25
  · linarith
  · show 0 < offs b₁ (b₁ + outward σ b₁ (x i).1 / 2)
    rw [offs_half hb]; norm_num
  · exact absurd ⟨by rw [h0]; norm_num, by linarith⟩ h

theorem toward_pos {q : ℝ} {a : ℝ × ℝ} (hq : 0 < q) (h : Toward q a z s) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ z = partWay a (s.1, s.2 + a.2) t := by
  obtain ⟨t, t0, t1, hz, hd⟩ := h
  refine ⟨t, lt_of_le_of_ne t0 fun h => ?_, t1, hz⟩
  subst h
  rcases hd with hd | hd
  · norm_num at hd
  · have e1 : z = a := by rw [hz]; exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
    rw [e1] at hd
    have : Service.sqDist a a = 0 := by unfold Service.sqDist; ring
    rw [this] at hd
    nlinarith

theorem foll_low (hR : OnRows x col Ξ) (hf : Inner n (x f).1) : (x f).2 ≤ Ξ - 3 / 2 := by
  have h1 : (1 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := by exact_mod_cast rk_pos (mem_palette col f)
  have h2 : (x f).2 = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := hR f hf
  linarith

/-- **How the target `z` of a leader can lie, seen from its place `p`**: on the way to `(b, Ξ)`, from a place that is not
outside, and if on the base column then between `lo` and `Ξ`; or not higher and not further inside, and if `B` holds, then from
the base column only outwards, or from below `lo`, or not at all. -/
def Kin (b Ξ lo : ℝ) (B : Prop) (p z : ℝ × ℝ) : Prop :=
  ((offs b p.1 ≤ 0 ∧ (offs b p.1 = 0 → lo ≤ p.2 ∧ p.2 ≤ Ξ)) ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ z = partWay p (b, Ξ) t) ∨
  (min (2 / 5) (offs b p.1) ≤ offs b z.1 ∧ z.2 ≤ p.2 ∧ (B → offs b p.1 = 0 → 0 < offs b z.1 ∨ p.2 < lo ∨ z = p))

/-- **Every *Look* gives a target of this kind.** -/
theorem kin_look (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hl : Leads x b l) (h0 : i = l ∨ (x l).1 = b)
    (hR : OnRows x col Ξ) (hh : TwoOwn x col b g g') (hi : Leads x b' i) (hρ : 0 < ρ)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : Toward ρ (x i) z s) {B : Prop}
    (hB : B → offs b' (x i).1 = 0 → bot col Ξ ≤ (x i).2 → (x i).2 ≤ Ξ →
      ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j))) :
    Kin b' Ξ (bot col Ξ) B (x i) z := by
  have hb' := base_ne hn hodd hi.1
  obtain ⟨t, t0, t1, hz⟩ := toward_pos hρ hT
  by_cases hG : ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)
  · left
    constructor
    · obtain ⟨a, -, hS⟩ := hG
      have hS' := (view_iff hQ a).1 hS
      have ho : offs b' (x i).1 ≤ 0 := not_lt.1 fun h =>
        (hS'.1 b' hi.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi.2).2 (SevenStretch.outside_of_offs hb' h)
      refine ⟨ho, fun h => ?_⟩
      have hb0 : (x l).1 = b := by
        rcases h0 with h1 | h1
        · subst h1
          have e2 := same_base hn hi hl
          subst e2
          exact SevenOver.offs_zero h
        · exact h1
      exact (spot_in hn hodd hc hi.1 (spot_of_sound hn hodd hc hl hb0 hR hh (hue_foll hi a) hS' hi)).2.2 h
    · rcases column_rule hn hodd hc hl h0 hR hh hi hQ hs hG with h | ⟨h, -⟩
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [hz, h]
        exact Prod.ext (by rw [part_fst, part_fst]; ring) (by rw [part_snd, part_snd]; ring)
      · refine ⟨t, t0.le, t1, ?_⟩
        rw [hz, h]
        exact Prod.ext rfl (by rw [part_snd, part_snd]; ring)
  · right
    obtain ⟨h1, h2, -⟩ := unsound_goes hn hi hb' hQ rfl hs (no_homeAt hR hh)
      (fun ⟨a, ha, hS⟩ => hG ⟨a, ha, (view_iff hQ a).2 hS⟩)
    refine ⟨?_, ?_, fun hb h => ?_⟩
    · rw [hz, part_fst, offs_mix hb']; exact le_mix t0.le t1 (min_le_right _ _) h1
    · rw [hz, part_snd]; exact mix_le t0.le t1 le_rfl (by show s.2 + (x i).2 ≤ _; linarith)
    rcases lt_or_ge (x i).2 (bot col Ξ) with h3 | h3
    · exact .inr (.inl h3)
    rcases le_or_gt (x i).2 Ξ with h4 | h4
    · obtain ⟨a, ha, hS⟩ := hB hb h h3 h4
      exact absurd ⟨a, ha, (view_iff hQ a).2 hS⟩ hG
    · left
      have h5 := high_out hn hb' hi hQ hs (no_home hR hh) hG h hh.1.1.1 (by linarith [foll_low hR hh.1.1.1])
      rw [hz, part_fst, offs_mix hb', h]
      have := mul_pos t0 h5
      simp only
      linarith

/-- The colour of the highest rank. -/
theorem top_colour (col : Fin n → Fin m) (i : Fin n) : ∃ q ∈ palette col, rk (palette col) q = (palette col).card := by
  have hne : (palette col).Nonempty := ⟨_, mem_palette col i⟩
  refine ⟨(palette col).max' hne, Finset.max'_mem _ _, ?_⟩
  unfold rk
  rw [Finset.filter_true_of_mem fun a ha => Finset.le_max' _ a ha]

/-- What a leader that rested on the base column at the height `h` has after a break, if every colour has a follower: out, or
below the lowest row. -/
def Lost (b lo h : ℝ) (p : ℝ × ℝ) : Prop := 0 < offs b p.1 ∨ (offs b p.1 = 0 ∧ h = lo ∧ p.2 < lo)

/-- **A leader on a row or at `Ξ`, if every colour has a follower**: a good view lets it rest, a break sends it to `Lost`, and
from there no view is good. -/
theorem full_look (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hl : Leads x b l) (hR : OnRows x col Ξ)
    (hh : TwoOwn x col b g g') (hρ : 0 < ρ) (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 s) (hT : Toward ρ (x l) z s) (hfull : ∀ q ∈ palette col, ¬ Lacks e col q)
    {h : ℝ} (hh0 : h = Ξ ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ h = row Ξ k)
    (hp : (offs b (x l).1 = 0 ∧ (x l).2 = h) ∨ Lost b (bot col Ξ) h (x l)) :
    ((¬ ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then a else col j))) →
      Lost b (bot col Ξ) h z) ∧
    ((∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then a else col j))) →
      z = x l ∧ ¬ Lost b (bot col Ξ) h (x l)) := by
  have hb := base_ne hn hodd hl.1
  obtain ⟨t, t0, t1, hz⟩ := toward_pos hρ hT
  constructor
  · intro hno
    have hG : ¬ ∃ a ∈ palette col, Sound n (palette col) (insert (((x l).1, 0), a) Q) := fun ⟨a, ha, hS⟩ =>
      hno ⟨a, ha, (view_iff hQ a).1 hS⟩
    obtain ⟨h1, h2, h3⟩ := unsound_goes hn hl hb hQ rfl hs (no_homeAt hR hh) hno
    have hz2 : z.2 ≤ (x l).2 := by
      rw [hz, part_snd]; exact mix_le t0.le t1 le_rfl (by show s.2 + (x l).2 ≤ _; linarith)
    have hz1 : min (2 / 5) (offs b (x l).1) ≤ offs b z.1 := by
      rw [hz, part_fst, offs_mix hb]; exact le_mix t0.le t1 (min_le_right _ _) h1
    rcases hp with ⟨p1, p2⟩ | p1 | ⟨p1, p2, p3⟩
    · rw [p1, min_eq_right (by norm_num)] at hz1
      rcases hz1.eq_or_lt with h4 | h4
      swap
      · exact .inl h4
      have h5 : ¬ 0 < offs b s.1 := fun h5 => by
        have := mul_pos t0 h5
        rw [hz, part_fst, offs_mix hb, p1] at h4
        simp only at h4
        linarith
      have h6 : offs b s.1 = 0 := le_antisymm (not_lt.1 h5) (by rwa [p1, min_eq_right (by norm_num)] at h1)
      have h7 : h = bot col Ξ := by
        by_contra hne
        obtain ⟨q, hq, hqr⟩ := top_colour col l
        have := hfull q hq
        unfold Lacks at this
        push Not at this
        obtain ⟨f, f1, f2⟩ := this
        have f1 := (Settle.inner_iff hn hc).2 f1
        have f3 : (x f).2 = bot col Ξ := by
          rw [hR f f1]
          show row Ξ (rk (palette col) (col f)) = row Ξ _
          rw [f2, hqr]
        have hk1 : (1 : ℝ) ≤ (palette col).card := by
          exact_mod_cast (rk_pos (mem_palette col l)).trans (rk_le (palette col) (col l))
        have eb : bot col Ξ = Ξ - (((palette col).card : ℝ) + 1 / 2) := rfl
        have h8 : bot col Ξ + 1 ≤ h := by
          rcases hh0 with h9 | ⟨k, k1, k2, h9⟩
          · rw [h9, eb]; linarith
          · have hk : k < (palette col).card := lt_of_le_of_ne k2 fun h => hne (by rw [h9, h]; rfl)
            have hk : ((k : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast hk
            rw [h9, eb]
            show _ ≤ Ξ - ((k : ℝ) + 1 / 2)
            linarith
        exact h5 (high_out hn hb hl hQ hs (no_home hR hh) hG p1 f1 (by rw [f3, p2]; linarith))
      refine .inr ⟨h4.symm, h7, ?_⟩
      have h8 : s ≠ ((x l).1, 0) := by
        refine h3 (fun ⟨H, hH⟩ => ?_) (by rw [p1]; norm_num)
        have := hH.1 _ (Finset.mem_image_of_mem x (Finset.mem_univ l)) b hl.1 hl.2
        rw [p1] at this
        norm_num at this
      have h9 : s.2 < 0 := lt_of_le_of_ne h2 fun h => h8 (Prod.ext (offs_inj hb (h6.trans p1.symm)) h)
      rw [hz, part_snd]
      have := mul_neg_of_pos_of_neg t0 h9
      simp only
      rw [← h7, ← p2]
      linarith
    · exact .inl (lt_of_lt_of_le (lt_min (by norm_num) p1) hz1)
    · rw [p1, min_eq_right (by norm_num)] at hz1
      rcases hz1.eq_or_lt with h4 | h4
      · exact .inr ⟨h4.symm, p2, lt_of_le_of_lt hz2 p3⟩
      · exact .inl h4
  · rintro ⟨a, ha, hS⟩
    have hG : ∃ a ∈ palette col, Sound n (palette col) (insert (((x l).1, 0), a) Q) := ⟨a, ha, (view_iff hQ a).2 hS⟩
    have hnl : ¬ Lost b (bot col Ξ) h (x l) := by
      rintro (p1 | ⟨p1, -, p3⟩)
      · exact (hS.1 b hl.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hl.2).2 (SevenStretch.outside_of_offs hb p1)
      · have := (spot_in hn hodd hc hl.1 (spot_of_sound hn hodd hc hl (SevenOver.offs_zero p1) hR hh (hue_foll hl a) hS
          hl)).2.2 p1
        linarith [this.1]
    refine ⟨?_, hnl⟩
    obtain ⟨p1, p2⟩ := hp.resolve_right hnl
    rcases column_rule hn hodd hc hl (.inl rfl) hR hh hl hQ hs hG with h1 | ⟨-, h1⟩
    · rw [hz, h1]
      exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
    · exfalso
      obtain ⟨k1, k2⟩ := h1 (SevenOver.offs_zero p1) (by
        rintro ⟨b₁, hb₁, -, q, hq, -, hall⟩
        obtain ⟨k, -, rfl⟩ := (hQ q).1 hq
        have := hfull (col k) (mem_palette col k)
        unfold Lacks at this
        push Not at this
        obtain ⟨f, f1, f2⟩ := this
        have f1 := (Settle.inner_iff hn hc).2 f1
        exact hall _ (in_sight hl hQ f1) f1.foll f2)
      rcases hh0 with h9 | ⟨k, k3, k4, h9⟩
      · exact k1 (by rw [p2, h9, sub_self])
      · refine k2 k k3 k4 ?_
        rw [p2, h9]
        show (0 : ℝ) = Ξ - (Ξ - ((k : ℝ) + 1 / 2)) - ((k : ℝ) + 1 / 2)
        ring

end spots

/-! ## Traps: what a leader leaves only once -/

section traps

variable {b Ξ lo o d r β : ℝ} {B : Prop} {K : ℝ × ℝ → ℝ × ℝ → Prop} {T Z : ℝ × ℝ → Prop}

theorem way_zero (p z : ℝ × ℝ) : partWay p z 0 = p :=
  Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)

theorem way_full (p z : ℝ × ℝ) : partWay p z 1 = z :=
  Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)

theorem way_same (p : ℝ × ℝ) (β : ℝ) : partWay p p β = p :=
  Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)

/-- On the way to its target the leader keeps the relation `Kin`. -/
theorem kin_move (hb : b ≠ 0) (hlo : lo ≤ Ξ) {p z : ℝ × ℝ} (h : Kin b Ξ lo B p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Kin b Ξ lo B (partWay p z β) z := by
  rcases h with ⟨⟨h1, h2⟩, t, t0, t1, rfl⟩ | ⟨h1, h2, h3⟩
  · have q0 : 0 ≤ t * β := mul_nonneg t0 b0
    have qt : t * β ≤ t := by nlinarith
    have q1 : t * β ≤ 1 := qt.trans t1
    have e0 : partWay p (partWay p (b, Ξ) t) β = partWay p (b, Ξ) (t * β) :=
      Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)
    rw [e0]
    obtain ⟨k1, k2⟩ := offs_home (Ξ := Ξ) hb p (t * β)
    refine .inl ⟨⟨?_, fun h => ?_⟩, ?_⟩
    · rw [k1]; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 q1) h1
    · rw [k1] at h
      rcases mul_eq_zero.1 h with h | h
      · rw [h, zero_mul] at k2
        constructor <;> linarith
      · obtain ⟨a1, a2⟩ := h2 h
        have a3 := mul_nonneg (sub_nonneg.2 q1) (sub_nonneg.2 a2)
        have a4 := mul_nonneg q0 (sub_nonneg.2 a2)
        constructor <;> linarith
    · by_cases hq : t * β = 1
      · have ht : t = 1 := le_antisymm t1 (by rw [← hq]; exact qt)
        refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [hq, ht, way_zero]
      · have hq' : 0 < 1 - t * β := sub_pos.2 (lt_of_le_of_ne q1 hq)
        have e1 : (t - t * β) / (1 - t * β) * (1 - t * β) = t - t * β := div_mul_cancel₀ _ hq'.ne'
        refine ⟨(t - t * β) / (1 - t * β), div_nonneg (by linarith) hq'.le, (div_le_one hq').2 (by linarith),
          Prod.ext ?_ ?_⟩
        · simp only [part_fst]; linear_combination (p.1 - b) * e1
        · simp only [part_snd]; linear_combination (p.2 - Ξ) * e1
  · right
    have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := by rw [part_fst, offs_mix hb]
    refine ⟨?_, by rw [part_snd]; exact le_mix b0 b1 h2 le_rfl, fun hB h => ?_⟩
    · rw [e1]
      rcases le_total (2 / 5) (offs b z.1) with h4 | h4
      · exact (min_le_left _ _).trans h4
      · rcases le_total (offs b p.1) (2 / 5) with h5 | h5
        · rw [min_eq_right h5] at h1; exact (min_le_right _ _).trans (mix_le b0 b1 h1 le_rfl)
        · rw [min_eq_left h5] at h1; exact (min_le_left _ _).trans h1
    · rw [e1] at h
      rcases lt_trichotomy (offs b p.1) 0 with h4 | h4 | h4
      · by_cases h5 : 0 < offs b z.1
        · exact .inl h5
        have a1 := mul_nonneg b0 (neg_nonneg.2 (not_lt.1 h5))
        have a0 := mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 h4.le)
        have a2 : (1 - β) * -offs b p.1 = 0 := le_antisymm (by linarith) a0
        have a3 : 1 - β = 0 := (mul_eq_zero.1 a2).resolve_right (neg_ne_zero.2 h4.ne)
        have a4 : β = 1 := by linarith
        exact .inr (.inr (by rw [a4, way_full]))
      · rcases h3 hB h4 with h5 | h5 | h5
        · exact .inl h5
        · refine .inr (.inl ?_)
          rw [part_snd]
          exact (mix_le b0 b1 le_rfl h2).trans_lt h5
        · exact .inr (.inr (by rw [h5, way_same]))
      · exact .inl (lt_of_lt_of_le (lt_min (by norm_num) h4) h1)

/-- **A trap**: a convex set `T` and a set `Z` with no common point.  Who is in `T` with a target of the kind `K` goes on in `T`
or to `Z`, and who is in `Z` stays there. -/
structure Trap (K : ℝ × ℝ → ℝ × ℝ → Prop) (T Z : ℝ × ℝ → Prop) : Prop where
  tt : ∀ p z β, T p → T z → 0 ≤ β → β ≤ 1 → T (partWay p z β)
  tz : ∀ p z β, T p → Z z → 0 ≤ β → β ≤ 1 → T (partWay p z β) ∨ Z (partWay p z β)
  zz : ∀ p z β, Z p → Z z → 0 ≤ β → β ≤ 1 → Z (partWay p z β)
  kt : ∀ p z, T p → K p z → T z ∨ Z z
  kz : ∀ p z, Z p → K p z → Z z
  dis : ∀ p, Z p → ¬ T p

/-- The ray of a follower: who leaves it gets on a steeper direction, and never back. -/
theorem trap_seg (hb : b ≠ 0) (ho : o < 0) (hd : 0 < d) : Trap (Kin b Ξ lo B) (Seg b Ξ o d) (Past b Ξ o d) where
  tt := by
    rintro p z β ⟨s, s0, s1, e1, e2⟩ ⟨s', s0', s1', e1', e2'⟩ b0 b1
    refine ⟨s + β * (s' - s), lt_of_lt_of_le (lt_min s0 s0') (le_mix b0 b1 (min_le_left _ _) (min_le_right _ _)),
      mix_le b0 b1 s1 s1', ?_, ?_⟩
    · rw [part_fst, offs_mix hb, e1, e1']; ring
    · rw [part_snd]; linear_combination (1 - β) * e2 + β * e2'
  tz := by
    rintro p z β ⟨s, s0, s1, e1, e2⟩ ⟨h1, h2⟩ b0 b1
    have hp : p.2 ≤ Ξ := by have := mul_pos s0 hd; linarith
    have hle : (partWay p z β).2 ≤ Ξ := by rw [part_snd]; exact mix_le b0 b1 hp h1
    have k1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := by rw [part_fst, offs_mix hb]
    have k2 : Ξ - (partWay p z β).2 = (1 - β) * (Ξ - p.2) + β * (Ξ - z.2) := by rw [part_snd]; ring
    rcases h2 with h2 | ⟨h2, h3⟩
    · rcases b0.eq_or_lt with h0 | h0
      · left; rw [← h0, way_zero]; exact ⟨s, s0, s1, e1, e2⟩
      · refine .inr ⟨hle, .inl ?_⟩
        rw [k1, k2, e1, e2]
        have := mul_pos h0 h2
        linarith
    · rcases b1.eq_or_lt with h0 | h0
      · right; rw [h0, way_full]; exact ⟨h1, .inr ⟨h2, h3⟩⟩
      · refine .inl ⟨(1 - β) * s, mul_pos (sub_pos.2 h0) s0, by nlinarith, ?_, ?_⟩
        · rw [k1, h2, e1]; ring
        · rw [k2, h3, e2]; ring
  zz := by
    rintro p z β ⟨h1, h2⟩ ⟨h1', h2'⟩ b0 b1
    have hle : (partWay p z β).2 ≤ Ξ := by rw [part_snd]; exact mix_le b0 b1 h1 h1'
    have k1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := by rw [part_fst, offs_mix hb]
    have k2 : Ξ - (partWay p z β).2 = (1 - β) * (Ξ - p.2) + β * (Ξ - z.2) := by rw [part_snd]; ring
    rcases b0.eq_or_lt with h0 | h0
    · rw [← h0, way_zero]; exact ⟨h1, h2⟩
    rcases b1.eq_or_lt with h0' | h0'
    · rw [h0', way_full]; exact ⟨h1', h2'⟩
    have h0' := sub_pos.2 h0'
    refine ⟨hle, ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩ <;> rcases h2' with h2' | ⟨h2', h3'⟩
    · left
      have := mul_pos h0 h2'
      have := mul_pos h0' h2
      rw [k1, k2]; linarith
    · left
      have := mul_pos h0' h2
      rw [k1, k2, h2', h3']; linarith
    · left
      have := mul_pos h0 h2'
      rw [k1, k2, h2, h3]; linarith
    · right
      rw [h3, h3'] at k2
      exact ⟨by rw [k1, h2, h2']; ring, by linarith⟩
  kt := by
    rintro p z ⟨s, s0, s1, e1, e2⟩ (⟨-, t, t0, t1, rfl⟩ | ⟨h1, h2, -⟩)
    · obtain ⟨k1, k2⟩ := offs_home (Ξ := Ξ) hb p t
      rcases t1.eq_or_lt with h0 | h0
      · right
        rw [h0, sub_self, zero_mul] at k1 k2
        rw [h0]
        exact ⟨by linarith, .inr ⟨k1, by linarith⟩⟩
      · refine .inl ⟨(1 - t) * s, mul_pos (sub_pos.2 h0) s0, by nlinarith, ?_, ?_⟩
        · rw [k1, e1]; ring
        · rw [k2, e2]; ring
    · have hneg : offs b p.1 < 0 := by rw [e1]; exact mul_neg_of_pos_of_neg s0 ho
      rw [min_eq_right (by linarith)] at h1
      by_cases hne : offs b z.1 ≠ offs b p.1 ∨ z.2 ≠ p.2
      · right
        have hp : p.2 ≤ Ξ := by have := mul_pos s0 hd; linarith
        exact past_of ho hd ⟨hp, by rw [e1, e2]; exact le_of_eq (by ring)⟩ h1 h2 hne
      · push Not at hne
        exact .inl ⟨s, s0, s1, hne.1.trans e1, by rw [hne.2]; exact e2⟩
  kz := by
    rintro p z h (⟨-, t, t0, t1, rfl⟩ | ⟨h1, h2, -⟩)
    · exact (kept_past hb ho hd).home p t h t0 t1
    · exact (kept_past hb ho hd).down p z h h1 h2
  dis := by
    rintro p ⟨-, h⟩ ⟨s, s0, -, e1, e2⟩
    rcases h with h | ⟨h, -⟩
    · rw [e1, e2] at h
      have : s * o * d - s * d * o = 0 := by ring
      linarith
    · rw [e1] at h
      exact (mul_neg_of_pos_of_neg s0 ho).ne h

/-- A set `G` of heights on the base column, left only outwards or to the heights `H`. -/
theorem trap_col {G H : ℝ → Prop} (hb : b ≠ 0) (gg : ∀ a c β, G a → G c → 0 ≤ β → β ≤ 1 → G (a + β * (c - a)))
    (gh : ∀ a c β, G a → H c → 0 ≤ β → β ≤ 1 → G (a + β * (c - a)) ∨ H (a + β * (c - a)))
    (hh : ∀ a c β, H a → H c → 0 ≤ β → β ≤ 1 → H (a + β * (c - a))) (dis : ∀ y, H y → ¬ G y)
    (kt : ∀ p z, (offs b p.1 = 0 ∧ G p.2) → K p z → (offs b z.1 = 0 ∧ G z.2) ∨ (0 < offs b z.1 ∨ (offs b z.1 = 0 ∧ H z.2)))
    (kz : ∀ p z, (0 < offs b p.1 ∨ (offs b p.1 = 0 ∧ H p.2)) → K p z → 0 < offs b z.1 ∨ (offs b z.1 = 0 ∧ H z.2)) :
    Trap K (fun p => offs b p.1 = 0 ∧ G p.2) (fun p => 0 < offs b p.1 ∨ (offs b p.1 = 0 ∧ H p.2)) where
  tt := by
    rintro p z β ⟨h1, h2⟩ ⟨h1', h2'⟩ b0 b1
    exact ⟨by rw [part_fst, offs_mix hb, h1, h1']; ring, gg _ _ _ h2 h2' b0 b1⟩
  tz := by
    rintro p z β ⟨h1, h2⟩ h' b0 b1
    have e1 : offs b (partWay p z β).1 = β * offs b z.1 := by rw [part_fst, offs_mix hb, h1]; ring
    rcases h' with h' | ⟨h1', h2'⟩
    · rcases b0.eq_or_lt with h0 | h0
      · left; rw [← h0, way_zero]; exact ⟨h1, h2⟩
      · exact .inr (.inl (by rw [e1]; exact mul_pos h0 h'))
    · have e2 : offs b (partWay p z β).1 = 0 := by rw [e1, h1', mul_zero]
      rcases gh _ _ _ h2 h2' b0 b1 with h3 | h3
      · exact .inl ⟨e2, h3⟩
      · exact .inr (.inr ⟨e2, h3⟩)
  zz := by
    intro p z β h h' b0 b1
    have e1 : offs b (partWay p z β).1 = (1 - β) * offs b p.1 + β * offs b z.1 := by rw [part_fst, offs_mix hb]; ring
    rcases b0.eq_or_lt with h0 | h0
    · rw [← h0, way_zero]; exact h
    rcases b1.eq_or_lt with h0' | h0'
    · rw [h0', way_full]; exact h'
    have h0' := sub_pos.2 h0'
    rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩
    · left; rw [e1]; exact add_pos (mul_pos h0' h) (mul_pos h0 h')
    · left; rw [e1, h1', mul_zero, add_zero]; exact mul_pos h0' h
    · left; rw [e1, h1, mul_zero, zero_add]; exact mul_pos h0 h'
    · right; exact ⟨by rw [e1, h1, h1']; ring, hh _ _ _ h2 h2' b0 b1⟩
  kt := kt
  kz := kz
  dis := by
    rintro p (h | ⟨-, h⟩) ⟨h1, h2⟩
    · exact h.ne' h1
    · exact dis _ h h2

theorem kin_out {p z : ℝ × ℝ} (h : Kin b Ξ lo B p z) (hp : 0 < offs b p.1) : 0 < offs b z.1 := by
  rcases h with ⟨⟨h1, -⟩, -⟩ | ⟨h1, -, -⟩
  · exact absurd hp (not_lt.2 h1)
  · exact lt_of_lt_of_le (lt_min (by norm_num) hp) h1

/-- The base column from `lo` to `Ξ`. -/
theorem trap_strip (hb : b ≠ 0) : Trap (Kin b Ξ lo B) (fun p => offs b p.1 = 0 ∧ (lo ≤ p.2 ∧ p.2 ≤ Ξ))
    (fun p => 0 < offs b p.1 ∨ (offs b p.1 = 0 ∧ p.2 < lo)) := by
  refine trap_col (G := fun y => lo ≤ y ∧ y ≤ Ξ) (H := fun y => y < lo) hb
    (fun a c β h h' b0 b1 => ⟨le_mix b0 b1 h.1 h'.1, mix_le b0 b1 h.2 h'.2⟩) (fun a c β h h' b0 b1 => ?_)
    (fun a c β h h' b0 b1 => (mix_le b0 b1 (le_max_left a c) (le_max_right a c)).trans_lt (max_lt h h'))
    (fun y h h' => absurd h'.1 (not_le.2 h)) ?_ ?_
  · rcases lt_or_ge (a + β * (c - a)) lo with h3 | h3
    · exact .inr h3
    · exact .inl ⟨h3, mix_le b0 b1 h.2 (by linarith [h.1, h.2])⟩
  · rintro p z ⟨h1, h2, h3⟩ (⟨-, t, t0, t1, rfl⟩ | ⟨k1, k2, -⟩)
    · obtain ⟨k1, k2⟩ := offs_home (Ξ := Ξ) hb p t
      have a1 := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 h3)
      have a2 := mul_nonneg t0 (sub_nonneg.2 h3)
      exact .inl ⟨by rw [k1, h1, mul_zero], by linarith, by linarith⟩
    · rw [h1, min_eq_right (by norm_num)] at k1
      rcases k1.eq_or_lt with k1 | k1
      · rcases lt_or_ge z.2 lo with k3 | k3
        · exact .inr (.inr ⟨k1.symm, k3⟩)
        · exact .inl ⟨k1.symm, k3, k2.trans h3⟩
      · exact .inr (.inl k1)
  · rintro p z (h | ⟨h1, h2⟩) hK
    · exact .inl (kin_out hK h)
    · rcases hK with ⟨⟨-, k1⟩, -⟩ | ⟨k1, k2, -⟩
      · exact absurd (k1 h1).1 (not_le.2 h2)
      · rw [h1, min_eq_right (by norm_num)] at k1
        rcases k1.eq_or_lt with k1 | k1
        · exact .inr ⟨k1.symm, k2.trans_lt h2⟩
        · exact .inl k1

/-- One point of the base column between `lo` and `Ξ`, if there is no break from there. -/
theorem trap_point (hb : b ≠ 0) (h1 : lo ≤ r) (h2 : r ≤ Ξ) (hB : B) : Trap (Kin b Ξ lo B) (fun p => offs b p.1 = 0 ∧ p.2 = r)
    (fun p => 0 < offs b p.1 ∨ (offs b p.1 = 0 ∧ r < p.2)) := by
  refine trap_col (G := fun y => y = r) (H := fun y => r < y) hb (fun a c β h h' b0 b1 => ?_) (fun a c β h h' b0 b1 => ?_)
    (fun a c β h h' b0 b1 => (lt_min h h').trans_le (le_mix b0 b1 (min_le_left a c) (min_le_right a c)))
    (fun y h h' => absurd h'.symm (ne_of_lt h)) ?_ ?_
  · show a + β * (c - a) = r
    rw [h, h']; ring
  · have := le_mix b0 b1 (le_of_eq h.symm) (le_of_lt h')
    rcases this.eq_or_lt with h3 | h3
    · exact .inl h3.symm
    · exact .inr h3
  · rintro p z ⟨k1, k2⟩ (⟨-, t, t0, t1, rfl⟩ | ⟨-, -, k3⟩)
    · obtain ⟨a1, a2⟩ := offs_home (Ξ := Ξ) hb p t
      rw [k1, mul_zero] at a1
      rw [k2] at a2
      have a3 := mul_nonneg t0 (sub_nonneg.2 h2)
      have a4 : r ≤ (partWay p (b, Ξ) t).2 := by linarith
      rcases a4.eq_or_lt with a4 | a4
      · exact .inl ⟨a1, a4.symm⟩
      · exact .inr (.inr ⟨a1, a4⟩)
    · rcases k3 hB k1 with k3 | k3 | k3
      · exact .inr (.inl k3)
      · exact absurd h1 (not_le.2 (by rw [← k2]; exact k3))
      · rw [k3]; exact .inl ⟨k1, k2⟩
  · rintro p z (h | ⟨k1, k2⟩) hK
    · exact .inl (kin_out hK h)
    · rcases hK with ⟨⟨-, k3⟩, t, t0, t1, rfl⟩ | ⟨-, -, k3⟩
      · obtain ⟨a1, a2⟩ := offs_home (Ξ := Ξ) hb p t
        rw [k1, mul_zero] at a1
        have a3 := mul_nonneg t0 (sub_nonneg.2 (k3 k1).2)
        exact .inr ⟨a1, by linarith⟩
      · rcases k3 hB k1 with k3 | k3 | k3
        · exact .inl k3
        · exact absurd (h1.trans k2.le) (not_le.2 k3)
        · rw [k3]; exact .inr ⟨k1, k2⟩

/-- What a *Look* does to a leader that rests at the height `h` of its base column, if every colour has a follower. -/
def Rest (b lo h : ℝ) (p z : ℝ × ℝ) : Prop :=
  ((offs b p.1 = 0 ∧ p.2 = h) → z = p ∨ Lost b lo h z) ∧ (Lost b lo h p → Lost b lo h z)

theorem trap_rest (hb : b ≠ 0) (h : ℝ) : Trap (Rest b lo h) (fun p => offs b p.1 = 0 ∧ p.2 = h) (Lost b lo h) := by
  refine trap_col (G := fun y => y = h) (H := fun y => h = lo ∧ y < lo) hb (fun a c β k k' b0 b1 => ?_)
    (fun a c β k k' b0 b1 => ?_) (fun a c β k k' b0 b1 => ⟨k.1, (mix_le b0 b1 (le_max_left a c) (le_max_right a c)).trans_lt
      (max_lt k.2 k'.2)⟩) (fun y k k' => absurd (k'.trans k.1) (ne_of_lt k.2)) (fun p z hp hK => ?_) (fun p z hp hK => hK.2 hp)
  · show a + β * (c - a) = h
    rw [k, k']; ring
  · have := mix_le b0 b1 (le_of_eq k) (le_of_lt (k'.2.trans_eq k'.1.symm))
    rcases this.eq_or_lt with k3 | k3
    · exact .inl k3
    · exact .inr ⟨k'.1, k3.trans_eq k'.1⟩
  · rcases hK.1 hp with h1 | h1
    · rw [h1]; exact .inl hp
    · exact .inr h1

/-- One event for one robot: a part of the way to its target, or a *Look* with a target of the kind `K`. -/
def Evt (K : ℝ × ℝ → ℝ × ℝ → Prop) (x z x' z' : ℝ × ℝ) : Prop :=
  (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ x' = partWay x z β ∧ z' = z) ∨ (x' = x ∧ z = x ∧ K x z')

theorem evt_kin (hb : b ≠ 0) (hlo : lo ≤ Ξ) {x z x' z' : ℝ × ℝ} (E : Evt (Kin b Ξ lo B) x z x' z') (h : Kin b Ξ lo B x z) :
    Kin b Ξ lo B x' z' := by
  rcases E with ⟨β, b0, b1, h1, h2⟩ | ⟨h1, -, h2⟩
  · rw [h1, h2]; exact kin_move hb hlo h b0 b1
  · rw [h1]; exact h2

/-- In `T` with a target in `T` or `Z`, or in `Z` with a target in `Z`. -/
def Held (T Z : ℝ × ℝ → Prop) (x z : ℝ × ℝ) : Prop := (T x ∧ (T z ∨ Z z)) ∨ (Z x ∧ Z z)

theorem held_next (h : Trap K T Z) {x z x' z' : ℝ × ℝ} (E : Evt K x z x' z') (H : Held T Z x z) : Held T Z x' z' := by
  rcases E with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2, hK⟩
  · rw [e1, e2]
    rcases H with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h.tt _ _ _ h1 h2 b0 b1, .inl h2⟩
    · exact (h.tz _ _ _ h1 h2 b0 b1).elim (fun h3 => .inl ⟨h3, .inr h2⟩) fun h3 => .inr ⟨h3, h2⟩
    · exact .inr ⟨h.zz _ _ _ h1 h2 b0 b1, h2⟩
  · rw [e1]
    rcases H with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact .inl ⟨h1, h.kt _ _ h1 hK⟩
    · exact .inr ⟨h1, h.kz _ _ h1 hK⟩

/-- Once the target is in `Z`, it is for ever. -/
theorem gone_next (h : Trap K T Z) {x z x' z' : ℝ × ℝ} (E : Evt K x z x' z') (H : Z z) : Z z' := by
  rcases E with ⟨β, b0, b1, -, e2⟩ | ⟨-, e2, hK⟩
  · rw [e2]; exact H
  · rw [e2] at H; exact h.kz _ _ H hK

/-- **A trap is left only once.** -/
theorem trap_block (h : Trap K T Z) {X Y : ℕ → ℝ × ℝ} {s a t : ℕ} (hsa : s ≤ a) (hat : a ≤ t)
    (E : ∀ u, s ≤ u → u < t → Evt K (X u) (Y u) (X (u + 1)) (Y (u + 1))) (h0 : K (X s) (Y s)) (h1 : T (X s)) (h2 : T (X t)) :
    T (X a) := by
  have H := SevenSpacedReturns.carry (S := fun u => Held T Z (X u) (Y u)) hsa (.inl ⟨h1, h.kt _ _ h1 h0⟩)
    fun u a1 a2 hu => held_next h (E u a1 (by omega)) hu
  rcases H with ⟨h3, -⟩ | h3
  · exact h3
  have h4 := SevenSpacedReturns.carry (S := fun u => Z (X u) ∧ Z (Y u)) hat h3 fun u a1 a2 hu => by
    rcases E u (by omega) a2 with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2, hK⟩
    · rw [e1, e2]; exact ⟨h.zz _ _ _ hu.1 hu.2 b0 b1, hu.2⟩
    · rw [e1]; exact ⟨hu.1, h.kz _ _ hu.1 hK⟩
  exact absurd h2 (h.dis _ h4.1)

/-- Without a *Look* the robot stays on one straight way. -/
theorem straight {X Y : ℕ → ℝ × ℝ} {s t : ℕ} (hst : s ≤ t)
    (E : ∀ u, s ≤ u → u < t → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ X (u + 1) = partWay (X u) (Y u) β ∧ Y (u + 1) = Y u) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ X t = partWay (X s) (Y s) β) ∧ Y t = Y s := by
  refine SevenSpacedReturns.carry (S := fun u => (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ X u = partWay (X s) (Y s) β) ∧ Y u = Y s) hst
    ⟨⟨0, le_rfl, zero_le_one, (way_zero _ _).symm⟩, rfl⟩ fun u a1 a2 ⟨⟨β, b0, b1, h1⟩, h2⟩ => ?_
  obtain ⟨γ, c0, c1, h3, h4⟩ := E u a1 a2
  refine ⟨⟨β + γ * (1 - β), add_nonneg b0 (mul_nonneg c0 (sub_nonneg.2 b1)), mix_le c0 c1 b1 le_rfl, ?_⟩, h4.trans h2⟩
  rw [h3, h2, h1]
  exact Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)

/-- **A convex set is left only once on a straight way.** -/
theorem still_block (tt : ∀ p z β, T p → T z → 0 ≤ β → β ≤ 1 → T (partWay p z β)) {X Y : ℕ → ℝ × ℝ} {s a t : ℕ} (hsa : s ≤ a)
    (hat : a ≤ t) (E : ∀ u, s ≤ u → u < t → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ X (u + 1) = partWay (X u) (Y u) β ∧ Y (u + 1) = Y u)
    (h1 : T (X s)) (h2 : T (X t)) : T (X a) := by
  obtain ⟨⟨β, b0, b1, k1⟩, k2⟩ := straight hsa fun u a1 a2 => E u a1 (by omega)
  obtain ⟨⟨γ, c0, c1, k3⟩, -⟩ := straight hat fun u a1 a2 => E u (by omega) a2
  rw [k2] at k3
  rcases b0.eq_or_lt with h0 | h0
  · rw [k1, ← h0, way_zero]; exact h1
  have g1 : β ≤ β + γ * (1 - β) := by linarith [mul_nonneg c0 (sub_nonneg.2 b1)]
  have g0 : 0 < β + γ * (1 - β) := lt_of_lt_of_le h0 g1
  have e1 : β / (β + γ * (1 - β)) * (β + γ * (1 - β)) = β := div_mul_cancel₀ _ g0.ne'
  have e2 : X a = partWay (X s) (X t) (β / (β + γ * (1 - β))) := by
    rw [k3, k1]
    refine Prod.ext ?_ ?_
    · simp only [part_fst]; linear_combination ((X s).1 - (Y s).1) * e1
    · simp only [part_snd]; linear_combination ((X s).2 - (Y s).2) * e1
  rw [e2]
  exact tt _ _ _ h1 h2 (div_nonneg b0 g0.le) ((div_le_one g0).2 g1)

/-- **The spots of a leader are `n + 2` traps.** -/
theorem regions {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} (hn : 5 ≤ n) (hodd : ¬ Odd n)
    (hc : Cells x e) (hb : Base n b) (q : Fin m) (Ξ : ℝ) : ∃ R : Fin n ⊕ Bool → ℝ × ℝ → Prop,
      (∀ p, Spot e col b Ξ q p → ∃ τ, R τ p) ∧ ∀ τ, (∀ p, R τ p → Spot e col b Ξ q p) ∧
        ∃ Z, Trap (Kin b Ξ (bot col Ξ) (¬ Lacks e col q)) (R τ) Z := by
  have hb0 := base_ne hn hodd hb
  have ray : ∀ f, ∃ Z, Trap (Kin b Ξ (bot col Ξ) (¬ Lacks e col q))
      (fun p => Fol e b f ∧ Seg b Ξ (arm e col b f).1 (arm e col b f).2 p) Z := fun f => by
    by_cases hf : Fol e b f
    · obtain ⟨-, a1, a2⟩ := arm_in (col := col) hn hodd hc hb hf
      have h1 : (fun p => Fol e b f ∧ Seg b Ξ (arm e col b f).1 (arm e col b f).2 p) =
          Seg b Ξ (arm e col b f).1 (arm e col b f).2 := funext fun p => propext (and_iff_right hf)
      rw [h1]
      exact ⟨_, trap_seg hb0 a1 a2⟩
    · refine ⟨fun _ => False, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro p z β h; exact absurd h.1 hf
      · intro p z β h; exact absurd h.1 hf
      · intro p z β h; exact h.elim
      · intro p z h; exact absurd h.1 hf
      · intro p z h; exact h.elim
      · intro p h; exact h.elim
  by_cases hL : Lacks e col q
  · refine ⟨Sum.elim (fun f p => Fol e b f ∧ Seg b Ξ (arm e col b f).1 (arm e col b f).2 p)
      (fun _ p => offs b p.1 = 0 ∧ (bot col Ξ ≤ p.2 ∧ p.2 ≤ Ξ)), ?_, ?_⟩
    · rintro p (⟨f, hf, h⟩ | ⟨h0, h | ⟨h, -⟩ | ⟨-, h⟩⟩)
      · exact ⟨.inl f, hf, h⟩
      · exact ⟨.inr true, h0, by rw [h]; exact bot_le, by rw [h]⟩
      · exact absurd hL h
      · exact ⟨.inr true, h0, h⟩
    · rintro (f | t)
      · exact ⟨fun p h => .inl ⟨f, h⟩, ray f⟩
      · exact ⟨fun p h => .inr ⟨h.1, .inr (.inr ⟨hL, h.2⟩)⟩, _, trap_strip hb0⟩
  · refine ⟨Sum.elim (fun f p => Fol e b f ∧ Seg b Ξ (arm e col b f).1 (arm e col b f).2 p)
      (fun t p => offs b p.1 = 0 ∧ p.2 = cond t Ξ (row Ξ (rk (palette col) q))), ?_, ?_⟩
    · rintro p (⟨f, hf, h⟩ | ⟨h0, h | ⟨-, h⟩ | ⟨h, -⟩⟩)
      · exact ⟨.inl f, hf, h⟩
      · exact ⟨.inr true, h0, h⟩
      · exact ⟨.inr false, h0, h⟩
      · exact absurd h hL
    · rintro (f | t)
      · exact ⟨fun p h => .inl ⟨f, h⟩, ray f⟩
      · cases t
        · exact ⟨fun p h => .inr ⟨h.1, .inr (.inl ⟨hL, h.2⟩)⟩, _, trap_point hb0 (row_mem q).1 (row_mem q).2 hL⟩
        · exact ⟨fun p h => .inr ⟨h.1, .inl h.2⟩, _, trap_point hb0 bot_le le_rfl hL⟩

end traps

/-! ## The run -/

section runs

open SevenOver (Looking)
open SevenSpacedReturns (carry)
open SevenCalls (Even even_of)
open SevenRayReturns (two_at looking order order_le later_on_column stays_out)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' Ξ : ℝ} {i j l g g' : Fin w.1.n}

theorem sees_iff {t : ℕ} (hR : OnRows (placesAt r α c t) w.1.col Ξ) (hh : TwoOwn (placesAt r α c t) w.1.col b g g') :
    Sees r α c t i ↔ ∃ a ∈ palette w.1.col, Sound w.1.n (palette w.1.col)
      (Finset.univ.image fun k => (placesAt r α c t k, if k = i then a else w.1.col k)) :=
  ⟨fun h => h.resolve_left fun ⟨H, h⟩ => no_home hR hh H ((Even.home_iff _ H).1 h), .inr⟩

/-- One event for a leader. -/
theorem evt_of (D : Even r α c e) {t : ℕ} (hl : Leads (placesAt r α c t) b l) (hh : TwoOwn (placesAt r α c t) w.1.col b g g')
    (hR : OnRows (placesAt r α c t) w.1.col Ξ) (hi : Leads (placesAt r α c t) b' i)
    (h0 : i = l ∨ (placesAt r α c t l).1 = b) {B : Prop}
    (hB : B → offs b' (placesAt r α c t i).1 = 0 → bot w.1.col Ξ ≤ (placesAt r α c t i).2 → (placesAt r α c t i).2 ≤ Ξ →
      ∃ a ∈ palette w.1.col, Sound w.1.n (palette w.1.col)
        (Finset.univ.image fun k => (placesAt r α c t k, if k = i then a else w.1.col k))) :
    Evt (Kin b' Ξ (bot w.1.col Ξ) B) (placesAt r α c t i) (aimsAt r α c t i) (placesAt r α c (t + 1) i)
      (aimsAt r α c (t + 1) i) ∧
    (Looking r α c t i → Kin b' Ξ (bot w.1.col Ξ) B (placesAt r α c (t + 1) i) (aimsAt r α c (t + 1) i)) := by
  have key : Looking r α c t i → Kin b' Ξ (bot w.1.col Ξ) B (placesAt r α c t i) (aimsAt r α c (t + 1) i) := by
    rintro ⟨-, -, -, Q, σ, s, hQ, hs, hT⟩
    exact kin_look D.n5 D.even (D.cells t) hl h0 hR hh hi (div_pos D.pos (D.stay t).1) hQ hs hT hB
  constructor
  · rcases D.event t i with h | h
    · exact .inl h
    · exact .inr ⟨congrFun h.1 i, h.2.1, key h⟩
  · intro h
    rw [congrFun h.1 i]
    exact key h

/-- At a good view of `i` the other leader `j` is at a spot. -/
theorem spot_at (D : Even r α c e) {t : ℕ} (hl : Leads (placesAt r α c t) b l) (h0 : (placesAt r α c t l).1 = b)
    (hh : TwoOwn (placesAt r α c t) w.1.col b g g') (hR : OnRows (placesAt r α c t) w.1.col Ξ) {b₁ : ℝ}
    (hi : Leads (placesAt r α c t) b₁ i) (hj : Leads (placesAt r α c t) b' j) (hG : Sees r α c t i) :
    ∃ a ∈ palette w.1.col, Spot e w.1.col b' Ξ (if j = i then a else w.1.col j) (placesAt r α c t j) := by
  obtain ⟨a, ha, hS⟩ := (sees_iff hR hh).1 hG
  exact ⟨a, ha, spot_of_sound D.n5 D.even (D.cells t) hl h0 hR hh (hue_foll hi a) hS hj⟩

/-- **Between two good views on the base column the leader stays on it, between the lowest row and `Ξ`.** -/
theorem column_strip (D : Even r α c e) {s t : ℕ} (hl : Leads (placesAt r α c s) b l)
    (hh : TwoOwn (placesAt r α c s) w.1.col b g g') (hst : s ≤ t)
    (hR : ∀ u, s ≤ u → u ≤ t → OnRows (placesAt r α c u) w.1.col Ξ) (hs : r.Looks s l) (hgs : Sees r α c s l)
    (h0 : (placesAt r α c s l).1 = b) (hgt : Sees r α c t l) (h1 : (placesAt r α c t l).1 = b) {u : ℕ} (hsu : s ≤ u)
    (hut : u ≤ t) : offs b (placesAt r α c u l).1 = 0 ∧ bot w.1.col Ξ ≤ (placesAt r α c u l).2 ∧
      (placesAt r α c u l).2 ≤ Ξ := by
  have hb := D.ne0 hl.1
  have base0 : offs b b = 0 := by rw [offs_end hb, sub_self, mul_zero]
  have key : ∀ v, s ≤ v → v ≤ t → Sees r α c v l → (placesAt r α c v l).1 = b → offs b (placesAt r α c v l).1 = 0 ∧
      bot w.1.col Ξ ≤ (placesAt r α c v l).2 ∧ (placesAt r α c v l).2 ≤ Ξ := fun v v1 v2 hv h => by
    have hlv := D.lead v hl
    obtain ⟨a, -, hS⟩ := spot_at D hlv h (two_at D v hh) (hR v v1 v2) hlv hlv hv
    have h2 : offs b (placesAt r α c v l).1 = 0 := by rw [h]; exact base0
    exact ⟨h2, (spot_in D.n5 D.even (D.cells v) hl.1 hS).2.2 h2⟩
  have ks := key s le_rfl hst hgs h0
  refine trap_block (trap_strip (Ξ := Ξ) (lo := bot w.1.col Ξ) (B := False) hb) (X := fun u => placesAt r α c u l)
    (Y := fun u => aimsAt r α c u l) hsu hut (fun v v1 v2 => (evt_of D (D.lead v hl) (two_at D v hh) (hR v v1 v2.le)
      (D.lead v hl) (.inl rfl) False.elim).1) ?_ ks (key t hst le_rfl hgt h1)
  refine .inl ⟨⟨ks.1.le, fun _ => ks.2⟩, 0, le_rfl, zero_le_one, ?_⟩
  rw [way_zero]
  exact (looking D hs).2.1

/-- A *Look* of the leader if every colour has a follower. -/
theorem full_at (D : Even r α c e) {t : ℕ} (hl : Leads (placesAt r α c t) b l) (hh : TwoOwn (placesAt r α c t) w.1.col b g g')
    (hR : OnRows (placesAt r α c t) w.1.col Ξ) (hfull : ∀ q ∈ palette w.1.col, ¬ Lacks e w.1.col q) {h : ℝ}
    (hh0 : h = Ξ ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ h = row Ξ k) (hk : Looking r α c t l)
    (hp : (offs b (placesAt r α c t l).1 = 0 ∧ (placesAt r α c t l).2 = h) ∨ Lost b (bot w.1.col Ξ) h (placesAt r α c t l)) :
    (¬ Sees r α c t l → Lost b (bot w.1.col Ξ) h (aimsAt r α c (t + 1) l)) ∧
    (Sees r α c t l → aimsAt r α c (t + 1) l = placesAt r α c t l ∧ ¬ Lost b (bot w.1.col Ξ) h (placesAt r α c t l)) := by
  obtain ⟨-, -, -, Q, σ, s, hQ, hs, hT⟩ := hk
  have := full_look D.n5 D.even (D.cells t) hl hR hh (div_pos D.pos (D.stay t).1) hQ hs hT hfull hh0 hp
  exact ⟨fun h => this.1 fun h' => h ((sees_iff hR hh).2 h'), fun h => this.2 ((sees_iff hR hh).1 h)⟩

/-- **If every colour has a follower, a leader does not return after a break that it began on its base column** after a good
view there. -/
theorem full_once (D : Even r α c e) {s a t : ℕ} (hl : Leads (placesAt r α c s) b l)
    (hh : TwoOwn (placesAt r α c s) w.1.col b g g') (hsa : s ≤ a) (hat : a < t)
    (hR : ∀ u, s ≤ u → u ≤ t → OnRows (placesAt r α c u) w.1.col Ξ) (hfull : ∀ q ∈ palette w.1.col, ¬ Lacks e w.1.col q)
    (hs : r.Looks s l) (hgs : Sees r α c s l) (h0 : (placesAt r α c s l).1 = b) (ha : r.Looks a l) (hga : ¬ Sees r α c a l)
    (ht : r.Looks t l) (hgt : Sees r α c t l) : False := by
  have hb := D.ne0 hl.1
  have base0 : offs b b = 0 := by rw [offs_end hb, sub_self, mul_zero]
  have k0 : offs b (placesAt r α c s l).1 = 0 := by rw [h0]; exact base0
  obtain ⟨h, hh'⟩ : ∃ h, h = (placesAt r α c s l).2 := ⟨_, rfl⟩
  have hh0 : h = Ξ ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ h = row Ξ k := by
    obtain ⟨a', ha', hS⟩ := spot_at D hl h0 hh (hR s le_rfl (by omega)) hl hl hgs
    rw [ite_eq_left rfl] at hS
    rcases hS with ⟨f, hf, s', s0, -, e1, -⟩ | ⟨-, h1 | ⟨-, h1⟩ | ⟨h1, -⟩⟩
    · obtain ⟨-, a2, -⟩ := arm_in (col := w.1.col) D.n5 D.even (D.cells s) hl.1 hf
      rw [k0] at e1
      exact absurd e1.symm (mul_neg_of_pos_of_neg s0 a2).ne
    · exact .inl (hh'.trans h1)
    · exact .inr ⟨_, rk_pos ha', rk_le _ _, hh'.trans h1⟩
    · exact absurd h1 (hfull a' ha')
  have T := trap_rest (lo := bot w.1.col Ξ) hb h
  have E : ∀ u, s ≤ u → u < t → Evt (Rest b (bot w.1.col Ξ) h) (placesAt r α c u l) (aimsAt r α c u l)
      (placesAt r α c (u + 1) l) (aimsAt r α c (u + 1) l) := fun u u1 u2 => by
    rcases D.event u l with hk | hk
    · exact .inl hk
    · refine .inr ⟨congrFun hk.1 l, hk.2.1, fun hp => ?_, fun hp => ?_⟩
      · have := full_at D (D.lead u hl) (two_at D u hh) (hR u u1 u2.le) hfull hh0 hk (.inl hp)
        by_cases hG : Sees r α c u l
        · exact .inl (this.2 hG).1
        · exact .inr (this.1 hG)
      · have := full_at D (D.lead u hl) (two_at D u hh) (hR u u1 u2.le) hfull hh0 hk (.inr hp)
        by_cases hG : Sees r α c u l
        · exact absurd hp (this.2 hG).2
        · exact this.1 hG
  have H := carry (S := fun u => Held (fun p => offs b p.1 = 0 ∧ p.2 = h) (Lost b (bot w.1.col Ξ) h) (placesAt r α c u l)
    (aimsAt r α c u l)) hsa (.inl ⟨⟨k0, hh'.symm⟩, .inl (by rw [(looking D hs).2.1]; exact ⟨k0, hh'.symm⟩)⟩)
    fun u a1 a2 hu => held_next T (E u a1 (by omega)) hu
  have H1 : Lost b (bot w.1.col Ξ) h (aimsAt r α c (a + 1) l) :=
    (full_at D (D.lead a hl) (two_at D a hh) (hR a hsa hat.le) hfull hh0 (looking D ha) (H.imp And.left And.left)).1 hga
  have H2 := carry (S := fun u => Lost b (bot w.1.col Ξ) h (aimsAt r α c u l)) (Nat.succ_le_of_lt hat) H1
    fun u a1 a2 hu => gone_next T (E u (by omega) a2) hu
  rw [(looking D ht).2.1] at H2
  exact ((full_at D (D.lead t hl) (two_at D t hh) (hR t (by omega) le_rfl) hfull hh0 (looking D ht) (.inr H2)).2 hgt).2 H2

theorem lead_at {n : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} (hn : 5 ≤ n) (hc : Cells x e) {b : ℝ} (hb : Base n b) :
    ∃ l, Leads x b l := by
  obtain ⟨j, hj, rfl⟩ := base_index (by omega) hb
  exact ⟨e.symm ⟨j, hj⟩, (Settle.lead_iff hn hc).2 ⟨hb, by rw [Equiv.apply_symm_apply]⟩⟩

/-- **At most `2 (n + 2)` returns find the leader exactly on its base column**, even `n`.  `a i < d i` are the times of a
sequence of returns, and at every good view `d i` the leader is on its base column.  HYPOTHESES: from the first good view to
the last one the followers rest on the rows of one `Ξ`, and two followers of the half of the leader have different colours. The
other leader is free. -/
theorem column_returns (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hl : Leads (placesAt r α c 0) b l)
    (hh : TwoOwn (placesAt r α c 0) w.1.col b g g') {N : ℕ} {a d : ℕ → ℕ} (hR : Returns r α c l N a d)
    (hrow : ∀ i < N, ∀ t, d 0 ≤ t → t ≤ d i → OnRows (placesAt r α c t) w.1.col Ξ)
    (hon : ∀ i < N, (placesAt r α c (d i) l).1 = b) : N ≤ 2 * (w.1.n + 2) := by
  obtain ⟨e, D⟩ := even_of hδ hr hn h2 hodd hF
  rcases Nat.eq_zero_or_pos N with hN | hN
  · omega
  obtain ⟨V, hV⟩ : ∃ V, V = d (N - 1) := ⟨_, rfl⟩
  have hd0 : ∀ i < N, d 0 ≤ d i := fun i hi => order_le hR (Nat.zero_le _) hi
  have hdV : ∀ i < N, d i ≤ V := fun i hi => by rw [hV]; exact order_le hR (by omega) (by omega)
  have rows : ∀ u, d 0 ≤ u → u ≤ V → OnRows (placesAt r α c u) w.1.col Ξ := by
    rw [hV]; exact hrow (N - 1) (by omega)
  have lk : ∀ i < N, r.Looks (d i) l := fun i hi => (hR.1 i hi).2.2.1.1
  have sg : ∀ i < N, Sees r α c (d i) l := fun i hi => (hR.1 i hi).2.2.2.1
  have strip : ∀ u, d 0 ≤ u → u ≤ V → offs b (placesAt r α c u l).1 = 0 ∧ bot w.1.col Ξ ≤ (placesAt r α c u l).2 ∧
      (placesAt r α c u l).2 ≤ Ξ := fun u u1 u2 =>
    column_strip D (D.lead (d 0) hl) (two_at D _ hh) (hdV 0 hN) rows (lk 0 hN) (sg 0 hN) (hon 0 hN)
      (by rw [hV]; exact sg _ (by omega)) (by rw [hV]; exact hon _ (by omega)) u1 u2
  have oncol : ∀ u, d 0 ≤ u → u ≤ V → (placesAt r α c u l).1 = b := fun u u1 u2 => SevenOver.offs_zero (strip u u1 u2).1
  by_cases hA : ∃ q ∈ palette w.1.col, Lacks e w.1.col q
  swap
  · by_contra hcon
    have h1 : 1 < N := by omega
    have o1 := order hR (i := 0) (j := 1) Nat.zero_lt_one h1
    obtain ⟨p1, ⟨p2, p3⟩, p4, p5, -⟩ := hR.1 1 h1
    exact full_once D (D.lead (d 0) hl) (two_at D _ hh) o1 p1 (fun u u1 u2 => rows u u1 (u2.trans (hdV 1 h1)))
      (fun q hq hL => hA ⟨q, hq, hL⟩) (lk 0 hN) (sg 0 hN) (hon 0 hN) p2.1 p3 p4.1 p5
  obtain ⟨q, hq, hLq⟩ := hA
  -- the other leader
  have hb := D.ne0 hl.1
  have hbb : -b ≠ b := fun h => hb (by linarith)
  obtain ⟨b', hb'⟩ : ∃ b', b' = -b := ⟨_, rfl⟩
  rw [← hb'] at hbb
  obtain ⟨j, hj⟩ := lead_at D.n5 (D.cells 0) (b := b') (by rw [hb']; exact (base_neg _ _).2 hl.1)
  have hjl : j ≠ l := fun h => hbb (by rw [h] at hj; exact same_base D.n5 hj hl)
  have only : ∀ u b₁ k, Leads (placesAt r α c u) b₁ k → (k = l ∧ b₁ = b) ∨ (k = j ∧ b₁ = b') := fun u b₁ k hk => by
    rcases two_bases D.even hl.1 hj.1 hbb hk.1 with h | h
    · rw [h] at hk; exact .inl ⟨Settle.lead_one D.n5 (D.cells u) hk (D.lead u hl), h⟩
    · rw [h] at hk; exact .inr ⟨Settle.lead_one D.n5 (D.cells u) hk (D.lead u hj), h⟩
  -- if the other leader is at a spot, the view of `l` is good
  have S1 : ∀ u, d 0 ≤ u → u ≤ V → Spot e w.1.col b' Ξ (w.1.col j) (placesAt r α c u j) → Sees r α c u l :=
    fun u u1 u2 h => by
    refine (sees_iff (rows u u1 u2) (two_at D u hh)).2 ⟨q, hq, sound_of_spot D.n5 D.even (D.cells u) (rows u u1 u2)
      (hue_foll (D.lead u hl) q) fun b₁ k hk => ?_⟩
    rcases only u b₁ k hk with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · rw [h1, h3, ite_eq_left rfl]
      exact .inr ⟨(strip u u1 u2).1, .inr (.inr ⟨hLq, (strip u u1 u2).2⟩)⟩
    · rw [h1, h3, ite_eq_right hjl]
      exact h
  -- if the colour of the other leader has a follower, that of `l` has none
  have hll : ¬ Lacks e w.1.col (w.1.col j) → Lacks e w.1.col (w.1.col l) := fun h => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hq
    rcases Settle.inner_or D.n5 (D.cells 0) k with h1 | ⟨b₁, h1⟩
    · exact absurd hk (hLq k ((Settle.inner_iff D.n5 (D.cells 0)).1 h1))
    · rcases only 0 b₁ k h1 with ⟨h3, -⟩ | ⟨h3, -⟩
      · rw [← h3, hk]; exact hLq
      · rw [← h3, hk] at h; exact absurd hLq h
  have Ej := fun u (u1 : d 0 ≤ u) (u2 : u ≤ V) => evt_of D (D.lead u hl) (two_at D u hh) (rows u u1 u2) (D.lead u hj)
    (.inr (oncol u u1 u2)) (B := ¬ Lacks e w.1.col (w.1.col j)) fun hB h3 h4 h5 => by
      refine ⟨q, hq, sound_of_spot D.n5 D.even (D.cells u) (rows u u1 u2) (hue_foll (D.lead u hj) q) fun b₁ k hk => ?_⟩
      rcases only u b₁ k hk with ⟨h1, h6⟩ | ⟨h1, h6⟩
      · rw [h1, h6, ite_eq_right hjl.symm]
        exact .inr ⟨(strip u u1 u2).1, .inr (.inr ⟨hll hB, (strip u u1 u2).2⟩)⟩
      · rw [h1, h6, ite_eq_left rfl]
        exact .inr ⟨h3, .inr (.inr ⟨hLq, h4, h5⟩)⟩
  -- the tags
  obtain ⟨R, hcov, hReg⟩ := regions (col := w.1.col) D.n5 D.even (D.cells 0) hj.1 (w.1.col j) Ξ
  have tag : ∀ i : Fin N, ∃ τ, R τ (placesAt r α c (d i) j) := fun i => by
    obtain ⟨a', -, hS⟩ := spot_at D (D.lead _ hl) (hon i i.isLt) (two_at D _ hh) (rows _ (hd0 i i.isLt) (hdV i i.isLt))
      (D.lead _ hl) (D.lead _ hj) (sg i i.isLt)
    rw [ite_eq_right hjl] at hS
    exact hcov _ hS
  choose ρ hρ using tag
  have apart : ∀ i k : Fin N, i < k → ρ i = ρ k → ((∃ u, d 0 ≤ u ∧ u < d i ∧ Looking r α c u j) ↔
      ∃ u, d 0 ≤ u ∧ u < d k ∧ Looking r α c u j) → False := fun i k hik he hp => by
    have o1 := order hR hik k.isLt
    have o2 := (hR.1 k k.isLt).1
    have o3 := hd0 i i.isLt
    have o4 := hdV k k.isLt
    have hk := hρ k
    rw [← he] at hk
    obtain ⟨Z, hZ⟩ := (hReg (ρ i)).2
    refine (hR.1 k k.isLt).2.1.2 (S1 (a k) (by omega) (by omega) ((hReg (ρ i)).1 _ ?_))
    by_cases hq' : ∃ u, d 0 ≤ u ∧ u < d i ∧ Looking r α c u j
    · obtain ⟨u, u1, u2, hu⟩ := hq'
      have hK := carry (S := fun v => Kin b' Ξ (bot w.1.col Ξ) (¬ Lacks e w.1.col (w.1.col j)) (placesAt r α c v j)
        (aimsAt r α c v j)) (Nat.succ_le_of_lt u2) ((Ej u u1 (by omega)).2 hu)
        fun v v1 v2 hv => evt_kin (D.ne0 hj.1) bot_le (Ej v (by omega) (by omega)).1 hv
      exact trap_block hZ (X := fun v => placesAt r α c v j) (Y := fun v => aimsAt r α c v j) o1 o2.le
        (fun v v1 v2 => (Ej v (by omega) (by omega)).1) hK (hρ i) hk
    · refine still_block hZ.tt (X := fun v => placesAt r α c v j) (Y := fun v => aimsAt r α c v j) o1 o2.le
        (fun v v1 v2 => ?_) (hρ i) hk
      exact (D.event v j).resolve_right fun hv => hq' (hp.2 ⟨v, by omega, v2, hv⟩)
  have inj : Function.Injective fun i : Fin N => (decide (∃ u, d 0 ≤ u ∧ u < d i ∧ Looking r α c u j), ρ i) := fun i k he => by
    obtain ⟨h1, h3⟩ := Prod.mk.inj he
    have h1 := decide_eq_decide.1 h1
    rcases lt_trichotomy i k with h | h | h
    · exact (apart i k h h3 h1).elim
    · exact h
    · exact (apart k i h h3.symm h1.symm).elim
  have := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum] using this

/-- **At most `3 n + 6` returns in all**, even `n`: the hypotheses of `column_returns`, but with no condition on the place of
the leader. -/
theorem all_returns (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hl : Leads (placesAt r α c 0) b l)
    (hh : TwoOwn (placesAt r α c 0) w.1.col b g g') {N : ℕ} {a d : ℕ → ℕ} (hR : Returns r α c l N a d)
    (hrow : ∀ i < N, ∀ t, d 0 ≤ t → t ≤ d i → OnRows (placesAt r α c t) w.1.col Ξ) : N ≤ 3 * w.1.n + 6 := by
  rcases Nat.lt_or_ge N (w.1.n + 2) with hN | hN
  · omega
  have := column_returns hδ hr hn h2 hodd hF hl hh (N := N - (w.1.n + 2)) (a := fun i => a (i + (w.1.n + 2)))
    (d := fun i => d (i + (w.1.n + 2)))
    ⟨fun i hi => hR.1 _ (by omega), fun i hi => by
      have := hR.2 (i + (w.1.n + 2)) (by omega)
      rwa [show i + (w.1.n + 2) + 1 = i + 1 + (w.1.n + 2) by omega] at this⟩
    (fun i hi t t1 t2 => hrow _ (by omega) t ((order_le hR (Nat.zero_le _) (by omega)).trans t1) t2)
    (fun i hi => later_on_column hδ hr hn h2 hodd hF hl hh hR hrow (by omega) (by omega))
  omega

/-- The same for slow returns, with any pause `E`. -/
theorem slow_all_returns (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hl : Leads (placesAt r α c 0) b l)
    (hh : TwoOwn (placesAt r α c 0) w.1.col b g g') {E N : ℕ} {a d : ℕ → ℕ} (hR : SevenSlowReturns.Slow r α c l E N a d)
    (hrow : ∀ i < N, ∀ t, d 0 ≤ t → t ≤ d i → OnRows (placesAt r α c t) w.1.col Ξ) : N ≤ 3 * w.1.n + 6 :=
  all_returns hδ hr hn h2 hodd hF hl hh hR.1 hrow

/-- **With changes of `Ξ`**: at most `K (3 n + 6)` returns, if the returns have `K` labels, and between two good views of one
label the followers rest on the rows of the `Ξ` of that label.  Nothing is asked between good views of different labels: there
`Ξ` may change and followers may be off their rows.  For a label with only one return nothing is asked at all. -/
theorem stretch_returns (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hl : Leads (placesAt r α c 0) b l)
    (hh : TwoOwn (placesAt r α c 0) w.1.col b g g') {N K : ℕ} {a d κ : ℕ → ℕ} {X : ℕ → ℝ} (hR : Returns r α c l N a d)
    (hκ : ∀ i < N, κ i < K) (hrow : ∀ i k, i < k → k < N → κ i = κ k → ∀ t, d i ≤ t → t ≤ d k →
      OnRows (placesAt r α c t) w.1.col (X (κ i))) : N ≤ K * (3 * w.1.n + 6) := by
  have fib : ∀ q ∈ Finset.range K, ((Finset.range N).filter fun i => κ i = q).card ≤ 3 * w.1.n + 6 := fun q _ => by
    rcases ((Finset.range N).filter fun i => κ i = q).eq_empty_or_nonempty with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨i0, hi0⟩ : ∃ i0, i0 = ((Finset.range N).filter fun i => κ i = q).min' h0 := ⟨_, rfl⟩
    obtain ⟨i1, hi1⟩ : ∃ i1, i1 = ((Finset.range N).filter fun i => κ i = q).max' h0 := ⟨_, rfl⟩
    have m0 := Finset.min'_mem _ h0
    have m1 := Finset.max'_mem _ h0
    rw [← hi0, Finset.mem_filter, Finset.mem_range] at m0
    rw [← hi1, Finset.mem_filter, Finset.mem_range] at m1
    have hsub : ((Finset.range N).filter fun i => κ i = q) ⊆ Finset.Icc i0 i1 := fun i hi =>
      Finset.mem_Icc.2 ⟨by rw [hi0]; exact Finset.min'_le _ _ hi, by rw [hi1]; exact Finset.le_max' _ _ hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    refine hcard.trans ?_
    rcases Nat.lt_or_ge i0 i1 with h01 | h01
    swap
    · omega
    refine all_returns hδ hr hn h2 hodd hF hl hh (Ξ := X (κ i0)) (a := fun i => a (i + i0)) (d := fun i => d (i + i0))
      ⟨fun i hi => hR.1 _ (by omega), fun i hi => ?_⟩ fun i hi t t1 t2 => ?_
    · have := hR.2 (i + i0) (by omega)
      rwa [show i + i0 + 1 = i + 1 + i0 by omega] at this
    · refine hrow i0 i1 h01 m1.1 (m0.2.trans m1.2.symm) t ?_ (t2.trans (order_le hR (by omega) m1.1))
      simpa only [Nat.zero_add] using t1
  have := Finset.card_le_mul_card_image_of_maps_to (s := Finset.range N) (t := Finset.range K) (f := κ)
    (fun i hi => Finset.mem_range.2 (hκ i (Finset.mem_range.1 hi))) _ fib
  rw [Finset.card_range, Finset.card_range] at this
  rwa [Nat.mul_comm] at this

end runs

end SevenColumnReturns

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
