module

public import MobilityMatters.Survey.Separation.Async.SevenOddTwo

/-!
# Seventh revision, odd teams, two colours: wrong signals after an entry are paid, with no hypothesis on the leader

`SevenOddTwo` gives a price for a *wrong call* (a follower gets a signal for another rank).  Its theorems take three things about the leader as hypotheses: at the call it is on its way outwards (`Paid.out`) and not up
(`Paid.down`), and it comes back to a service or homecoming (`Paid.back`).  This file derives the first two from the run and does without the third.  **`SevenOddLeft.LooseTwo` stays open.**

**Results.**

* `way_look`, `way_run`, `Way.wrong`: let `f` be a follower that has not risen.  At every *Look* the leader starts a way outwards or on the middle column, or a way not below `f`, or a way on a ray of a level `Ξ` that is not below `f`.
  On a ray or a way home under `Ξ` it meets a wrong signal point only for a level above `Ξ`.  So a wrong signal **under the height of `f`** is given only on a way outwards that does not go up.
* `entry_out`: this holds after every `Entry`, for every odd `n ≥ 5` and any number of colours.
* `rest_out`: the same for **any** wrong signal under a level for which all other followers are good, with no hypothesis on `f`, if at least three followers rested when the leader *Looked* last.  So `Paid.out` or `Paid.down` can fail only if all followers but at most two had an old
  target at that *Look* (`n = 7`: at least four of six).
* `lower_next`, `Call.pays_next`, `Calls.sum_le`: **wrong signals after which the leader does not come back.**  If it does not, the next wrong signal (another follower or another rank) is on the same way outwards, and its level is
  lower by the same `cost`.  So of any number of such signals **only the last one can be unpaid**.
* `entry_three`, `entry_few`: seven robots, two colours, after an entry, as long as a follower `f` that reads no last signal from below is at most `1/10` lower than at the entry.  **At most three followers get targets that are too
  low** (`Low`), and two further followers beside `f` get none.  After the third one the leader *Looks* no more from the places of a service or of a homecoming in this time.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the
paper.  The price, the budget and the bounds are ours and are not in the paper.

## Status

`Run` is: `0 < δ`, admitted run, `n ≥ 5`, two colours or more, and from the first time on the cells stay (`Stay`) and `Fix` holds (odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads).  `Calm` is: up to the last
time `f` does not *Look* in a state `Raised`, that is, at a last signal for a row above it.

| statement | status | hypotheses |
|---|---|---|
| `lead_kind`, `way_look` | PROVED | `Fix`, one *Look* of the leader |
| `Ray.sig`, `Way.wrong` | PROVED | `Fix`; the signal is under a level not above `Ξ`, or under the height of `f` |
| `lower_next` | PROVED | `Fix` at both times; two different signals; in between `Rel` |
| `foll_low` | PROVED | `Fix`, not `Raised` |
| `not_raised` | PROVED | `Fix`; two other followers on the height of `i` or on their rows under it |
| `stays_low`, `way_run` | PROVED | `Run`, `Calm`; the first target of `f` is not above it; for `way_run` also `Way` at the start |
| `Call.pays_back`, `Call.pays_next` | PROVED | `Run`, `Calm`, `Way` at the first call; for `pays_back` a *Look* from the places of a service or homecoming |
| `Calls.sum_le`, `Calls.sum_back` | PROVED | `Run`, `Calls` (it contains `Calm`, and `Way` at the start) |
| `Low.call` | PROVED | `Run`, `Low` |
| `three_low` | PROVED | `Run`, `n = 7`, exactly two colours, `Calm`, `Way` at the start, `f` at most `1/10` lower at the end, three different followers with `Low` |
| `entry_way`, `entry_fix` | PROVED | an `Entry`, odd `n ≥ 5` (`entry_fix`: also an admitted run and two colours or more) |
| `entry_out` | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, `Entry`, `Calm`, a wrong signal under the height of `f` |
| `entry_three`, `entry_few` | PROVED | the same with `n = 7` and exactly two colours; `f` at most `1/10` lower at the end (`entry_three`: and three different followers with `Low`) |
| `keep_last`, `Leg.move`, `Leg.look`, `Leg.no_wrong`, `lead_leg` | PROVED | `Fix`, three followers `A` that rest at the start of the leg |
| `rest_out` | PROVED | `Run`; the leader *Looks* at `s` and not again before `u`; three followers rest at `s`; at `u` the leader is on the signal point of `a` for a rank that is not the rank of `a`, under a level `L`, and all other followers are good for `L` (`hg`) |
| `SevenOddLeft.LooseTwo` | OPEN | |

**What `Low` counts.**  A new target of `a` below its row under the height of `f`, given while the leader is off the middle column and at most `1` above `f`, and not by rule W.  So a target from a last signal,
given while the leader is on the middle column, is left out.  A target that is too low for another level, or one given
while `f` is itself on its row, is not counted.

**What is still a hypothesis.**  `Calm`: `f` could rise by a last signal, by less than `1/4`.  `not_raised` excludes this at every *Look* at which two other followers stand on the height of `f` or on their rows under it; that such
followers are there at all these times is not derived.  `f` at most `1/10` lower: this is what one use of rule W allows; that `f` stays there is not derived.

## Open

1. `Paid.out` and `Paid.down` for a wrong signal when no follower on its level has stayed calm **and** at most two followers rested at the last *Look* of the leader.  No run with a failure is known, and none is excluded.
2. From two followers that get no low target to the end of the run (`Closed`, over, or at rest) within a constant times `epochs`, with several old low targets.  `entry_few` gives no bound on epochs.
3. What the run does after the last, unpaid signal, except that there is no further `Back` *Look* and no further low follower while `f` waits.
4. `n = 5`: three columns cost less than `1/10` there by the program of task 7522, so this argument does not settle it.  `n ≥ 9`: `Calls.sum_le` holds, but the numbers are not proved in Lean.

The figure `.1021` of `SevenOddTwo` is not used for a split of the colours: `three_cost` is about **any** three different columns, so it holds for every split of seven robots into two colours.
-/

@[expose] public section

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

namespace SevenOddPrice

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv foll_iff same_col sig_dec offs_mid)
open SevenSpanMid (rr row_eq rr_one Gd Mv LastSig)
open SevenMixed (Turn Snd)
open SevenOddHeld (Fix Brk lead_see event rad)
open SevenReturns (Stay)
open SevenOddTwo (cost cost_pos Rel Hom Back Paid Lifts look_out foll_le call_level outwards three_cost)

/-! ## The way of the leader and a follower that has not risen -/

section grid

variable {n m k k' : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l a b f g i : Fin n} {p z : ℝ × ℝ} {L Ξ Ξ' ρ β : ℝ}

/-- The leader is on the middle column and stays there or goes sideways, or it goes outwards and not up; `z` is its target. -/
def Free (x : Fin n → ℝ × ℝ) (l : Fin n) (z : ℝ × ℝ) : Prop :=
  ((x l).1 = 0 ∧ (z.1 = 0 ∨ z.2 = (x l).2)) ∨ (Out (x l) z (fun _ : Fin n => False) x ∧ z.2 ≤ (x l).2)

/-- The leader is on the ray from `(0, Ξ)` to the right signal point of `q`, at the fraction `t`, on its way to the fraction `t'`. -/
structure Ray (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) (q : Fin n) (t t' : ℝ) : Prop where
  ql : q ≠ l
  t0 : 0 ≤ t
  t1 : t ≤ 1
  s0 : 0 ≤ t'
  s1 : t' ≤ 1
  at_x : x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t
  at_z : z = onWay 0 Ξ (signalFor col x 0 Ξ q) t'

/-- The leader is on its home line above `Ξ`. -/
def Line (x : Fin n → ℝ × ℝ) (l : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) : Prop :=
  ∃ d σ τ : ℝ, |d| ≤ 2 / 5 ∧ 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ x l = (σ * d, Ξ + σ * |d| / 4) ∧ z = (τ * d, Ξ + τ * |d| / 4)

/-- **The way of the leader, seen from the follower `f`**: `Free`; or its whole way is not below `f`; or it is on a ray of a level `Ξ`, outwards or home, and `f` is not above `Ξ`. -/
def Way (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l f : Fin n) (z : ℝ × ℝ) : Prop :=
  Free x l z ∨ ((x f).2 ≤ (x l).2 ∧ (x f).2 ≤ z.2) ∨ ∃ Ξ q t t', (x f).2 ≤ Ξ ∧ Ray col x l z Ξ q t t'

theorem gd_le (h : Gd col x Ξ i) : (x i).2 ≤ Ξ := by
  rcases h with h | h
  · exact h.le
  · rw [h, row_eq]; linarith [rr_one col i]

/-- All followers are good for one level only. -/
theorem gd_one (C : Fix col x y e l) (h : ∀ j, j ≠ l → Gd col x Ξ j) (h' : ∀ j, j ≠ l → Gd col x Ξ' j) : Ξ = Ξ' := by
  obtain ⟨p, q, hp, hq, hpq⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  have hne : (rr col p : ℝ) ≠ rr col q := by exact_mod_cast hpq
  have r1 := rr_one col p
  have r2 := rr_one col q
  by_contra hc
  rcases h p hp with h1 | h1 <;> rcases h q hq with h3 | h3 <;> rcases h' p hp with h4 | h4 <;> rcases h' q hq with h5 | h5 <;>
    (try simp only [row_eq] at h1 h3 h4 h5) <;> first | exact hc (by linarith) | exact hne (by linarith)

theorem ray_rad (C : Fix col x y e l) {q : Fin n} {t : ℝ} (hq : q ≠ l) (h : p = onWay 0 Ξ (signalFor col x 0 Ξ q) t) : rad Ξ p = t ^ 2 / 9 := by
  have c1 := (C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl).1
  have e1 : p.1 = t * (signalFor col x 0 Ξ q).1 := by rw [h]; unfold onWay; simp only; ring
  have e2 : p.2 = Ξ + t * ((signalFor col x 0 Ξ q).2 - Ξ) := by rw [h]; rfl
  unfold rad at c1 ⊢
  rw [e1, e2]; linear_combination t ^ 2 * c1

theorem way_mix {S : ℝ × ℝ} {t t' : ℝ} : partWay (onWay 0 Ξ S t) (onWay 0 Ξ S t') β = onWay 0 Ξ S (t + β * (t' - t)) := by
  unfold partWay onWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem way_mid {S : ℝ × ℝ} : onWay 0 Ξ S 0 = (0, Ξ) := by
  unfold onWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem way_end {S : ℝ × ℝ} : onWay 0 Ξ S 1 = S := by
  unfold onWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- **What a *Look* of the leader starts**: a free way; or all followers are good for one level `Ξ`, and it goes home on the home line above `Ξ`, or on a ray of `Ξ` outwards, or home on such a ray, and then a follower whose signal point
it leaves is on its row. -/
theorem lead_kind (C : Fix col x y e l) (hT : Turn col x l ρ z) : Free x l z ∨ ∃ Ξ, (∀ j, j ≠ l → Gd col x Ξ j) ∧
    (Line x l z Ξ ∨ ∃ q t t', Ray col x l z Ξ q t t' ∧ (t ≤ t' ∨ (t' ≤ t ∧ ∀ j, j ≠ l → x l = signalFor col x 0 Ξ j → (x j).2 = rowOf col Ξ j))) := by
  obtain ⟨f, hf, -⟩ := SevenSpanOdd.fourth C.hn l l l
  by_cases hH : ∃ V, (x l).1 ≠ 0 ∧ Hom x l V
  · obtain ⟨V, h0, hV⟩ := hH
    have hfV := hV.1 f hf
    obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, rfl, -⟩ := hT
    have hA := SevenSpan.pts_iff hQ
    have hh : HomeAt n (pts Q (x l).1) (V - (x l).2) := (SevenSpan.home_iff hA).2
      ⟨fun j hj => by rw [hV.1 j ((foll_iff C.ho C.hn C.hc C.hl).1 hj)],
        fun b j hb => by
          obtain ⟨h1, h3⟩ := C.ld hb
          rw [h1, h3, offs_mid]
          exact ⟨⟨abs_nonneg _, hV.2.1⟩, by linarith [hV.2.2]⟩, 0, l, C.hl, h0⟩
    rcases hs with ⟨-, H, hH', hs⟩ | ⟨hno, -⟩
    swap
    · exact absurd ⟨_, hh⟩ hno
    have hHV := ((SevenSpan.home_iff hA).1 hH').1 f (C.inn hf)
    rcases hs with ⟨hu, -⟩ | ⟨-, b, hb, -, ht⟩
    · exact absurd C.hl (SevenSpan.not_lead hu)
    obtain rfl := (base_odd C.ho).1 hb
    refine .inr ⟨V, fun j hj => .inl (hV.1 j hj), .inl ⟨(x l).1, 1, 1 - β, hV.2.1, zero_le_one, le_rfl, by linarith, by linarith, ?_, ?_⟩⟩
    · exact Prod.ext (by simp only; ring) (by simp only; rw [hV.2.2]; ring)
    · unfold partWay
      rw [ht]
      refine Prod.ext ?_ ?_ <;> simp only
      · ring
      · rw [← hHV, hfV]; linear_combination (1 - β) * hV.2.2
  by_cases h0 : (x l).1 = 0
  · have hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := fun ⟨h, hW⟩ => by
      have := (((SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW).1 0 l C.hl).1
      rw [offs_mid, h0, abs_zero] at this; norm_num at this
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h, -⟩ | hB | ⟨-, hS⟩
    · exact absurd h0 h
    · exact .inl (.inl ⟨h0, hB.mid h0⟩)
    rcases hS with h | ⟨-, ⟨M, hP, -⟩ | ⟨Ξ, hg, β, b0, b1, ⟨-, hx, q, hq, h⟩ | ⟨h, -⟩ | ⟨-, h⟩⟩⟩
    · exact .inl (.inl ⟨h0, .inr (by rw [h])⟩)
    · obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
      rcases SevenSpanMid.col_look C.ho C.hn C.hc C.hl h0 ⟨Q, σ, β, t, hQ, hs, b0, b1, hz⟩ with h | h | h | ⟨Ξ, hg, ⟨j, hj, hne⟩, -⟩
      · exact .inl (.inl ⟨h0, .inl h.1⟩)
      · exact .inl (.inl ⟨h0, .inr h⟩)
      · exact .inl (.inl ⟨h0, .inl h.1⟩)
      · exact absurd ((SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hg).2 j hj) hne
    · exact .inr ⟨Ξ, hg, .inr ⟨q, 0, β, ⟨hq, le_rfl, zero_le_one, b0, b1, by rw [way_mid]; exact Prod.ext h0 hx, h⟩, .inl b0⟩⟩
    · exact absurd h0 h
    · exact .inl (.inl ⟨h0, .inl (by rw [h]; unfold partWay; simp only; rw [h0]; ring)⟩)
  by_cases hS : ∃ Ξ, Srv col x l Ξ
  swap
  · exact .inl (.inr (look_out C h0 (fun V hV => hH ⟨V, h0, hV⟩) (fun Ξ h => hS ⟨Ξ, h⟩) hT))
  obtain ⟨Ξ₀, hS⟩ := hS
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := id hS
  have hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := fun ⟨h, hW⟩ => by
    have := (((SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW).1 0 l C.hl).1
    rw [offs_mid] at this
    linarith [(C.ray hq t0 t1 ht).2.2.2]
  have home : ∀ β, 0 ≤ β → β ≤ 1 → z = partWay (x l) (0, Ξ₀) β → Ray col x l z Ξ₀ q t (t + β * (0 - t)) := fun β b0 b1 hz =>
    ⟨hq, t0, t1, by nlinarith, by nlinarith, ht, by rw [← way_mix, way_mid, ← ht]; exact hz⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h⟩ | hB | ⟨-, hD⟩
  · exact absurd ⟨V, h0, h⟩ hH
  · exact .inl (.inr ⟨(hB.out h0).mono fun _ h => h.elim, hB.le⟩)
  rcases hD with h | ⟨hG, ⟨M, hP, hz⟩ | ⟨Ξ, hg, β, b0, b1, ⟨h, -⟩ | ⟨-, q', hq', s, s0, hx, hz⟩ | ⟨hrow, hz⟩⟩⟩
  · rw [h]; exact .inl (.inr ⟨Out.self h0, le_rfl⟩)
  · obtain ⟨β, b0, b1, hz⟩ := hz h0
    have hg := hG Ξ₀ h0 hS
    obtain ⟨h1, h3⟩ := SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hg
    exact .inr ⟨Ξ₀, hg, .inr ⟨q, t, _, home β b0 b1 (by rw [h1]; exact hz), .inr ⟨by nlinarith, fun j hj _ => h3 j hj⟩⟩⟩
  · exact absurd h h0
  · obtain rfl := gd_one C hg (hG Ξ₀ h0 hS)
    have h1 := (C.ray hq t0 t1 ht).1
    rw [ray_rad C hq' hx] at h1
    have s1 : s ≤ 1 := by nlinarith
    exact .inr ⟨Ξ, hg, .inr ⟨q', s, s + β * (1 - s), ⟨hq', s0.le, s1, by nlinarith, by nlinarith, hx, by
      rw [← way_mix, way_end, ← hx]; exact hz⟩, .inl (by nlinarith)⟩⟩
  · obtain rfl := gd_one C hg (hG Ξ₀ h0 hS)
    exact .inr ⟨Ξ, hg, .inr ⟨q, t, _, home β b0 b1 hz, .inr ⟨by nlinarith, fun j hj => hrow j hj h0⟩⟩⟩

theorem Line.high (h : Line x l z Ξ) : Ξ ≤ (x l).2 ∧ Ξ ≤ z.2 := by
  obtain ⟨d, σ, τ, -, s0, -, t0, -, hx, hz⟩ := h
  rw [hx, hz]
  constructor <;> simp only <;> nlinarith [mul_nonneg s0 (abs_nonneg d), mul_nonneg t0 (abs_nonneg d)]

/-- **Every *Look* of the leader starts such a way**, whatever the follower `f`. -/
theorem way_look (C : Fix col x y e l) (hf : f ≠ l) (hT : Turn col x l ρ z) : Way col x l f z := by
  rcases lead_kind C hT with h | ⟨Ξ, hg, h | ⟨q, t, t', h, -⟩⟩
  · exact .inl h
  · have h1 := gd_le (hg f hf)
    exact .inr (.inl ⟨h1.trans h.high.1, h1.trans h.high.2⟩)
  · exact .inr (.inr ⟨Ξ, q, t, t', gd_le (hg f hf), h⟩)

theorem Free.move (h : Free x l z) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hm : x' l = partWay (x l) z β) : Free x' l z := by
  have e1 : (x' l).1 = (x l).1 + β * (z.1 - (x l).1) := by rw [hm]; rfl
  have e2 : (x' l).2 = (x l).2 + β * (z.2 - (x l).2) := by rw [hm]; rfl
  rcases h with ⟨h0, h⟩ | ⟨h, hd⟩
  · rcases h with h | h
    · exact .inl ⟨by rw [e1, h0, h]; ring, .inl h⟩
    by_cases h1 : (x' l).1 = 0
    · exact .inl ⟨h1, .inr (by rw [e2, h]; ring)⟩
    · refine .inr ⟨?_, by rw [e2, h]; linarith⟩
      rw [hm] at h1 ⊢
      exact SevenSpanMid.out_of_col b0 b1 h0 h h1
  · refine .inr ⟨?_, by rw [e2]; nlinarith⟩
    rw [hm]
    exact (h.move b0 b1).mono fun _ h => h.elim

theorem Ray.move {q : Fin n} {t t' : ℝ} (h : Ray col x l z Ξ q t t') (C : Fix col x y e l) (C' : Fix col x' y' e l) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hm : x' l = partWay (x l) z β) : Ray col x' l z Ξ q (t + β * (t' - t)) t' := by
  obtain ⟨hq, t0, t1, t0', t1', hx, hz⟩ := h
  have hs : signalFor col x' 0 Ξ q = signalFor col x 0 Ξ q := by unfold signalFor; rw [C.same C' hq]
  exact ⟨hq, by nlinarith, by nlinarith, t0', t1', by rw [hs, hm, hx, hz, way_mix], by rw [hs]; exact hz⟩

theorem Free.out (h : Free x l z) (h0 : (x l).1 ≠ 0) : Out (x l) z (fun _ : Fin n => False) x ∧ z.2 ≤ (x l).2 :=
  h.resolve_left fun h => h0 h.1

/-- **A move keeps it**, if `f` does not rise. -/
theorem Way.move (h : Way col x l f z) (C : Fix col x y e l) (C' : Fix col x' y' e l) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hm : x' l = partWay (x l) z β)
    (hle : (x' f).2 ≤ (x f).2) : Way col x' l f z := by
  rcases h with h | ⟨h, h'⟩ | ⟨Ξ, q, t, t', hfΞ, h⟩
  · exact .inl (h.move b0 b1 hm)
  · have e2 : (x' l).2 = (x l).2 + β * (z.2 - (x l).2) := by rw [hm]; rfl
    exact .inr (.inl ⟨by rw [e2]; nlinarith, by linarith⟩)
  · exact .inr (.inr ⟨Ξ, q, _, t', hle.trans hfΞ, h.move C C' b0 b1 hm⟩)

/-- **On a ray of `Ξ` the leader meets no signal point under a level below `Ξ`**, and under a level not above `Ξ` only the right one, at the end of the ray. -/
theorem Ray.sig {q : Fin n} {t t' : ℝ} (h : Ray col x l z Ξ q t t') (C : Fix col x y e l) (al : a ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 L (x a).1 k) (hL : L ≤ Ξ) : t = 1 ∧ a = q ∧ k = rr col a ∧ L = Ξ := by
  obtain ⟨c1, c2, -, c4, -⟩ := C.facts al k1 k2 hs
  have h1 := ray_rad C h.ql h.at_x
  have t0 := h.t0
  have t1 := h.t1
  unfold rad at c1 h1
  have h3 : ((x l).2 - L) ^ 2 ≤ ((x l).2 - Ξ) ^ 2 := by nlinarith
  obtain rfl : t = 1 := by nlinarith
  have hx := h.at_x
  rw [way_end] at hx
  obtain ⟨rfl, h4⟩ := C.dec al h.ql k1 k2 (rk_pos (mem_palette col q)) (rk_le _ _) hs hx
  refine ⟨rfl, rfl, h4, ?_⟩
  have h6 := congrArg Prod.snd (hs.symm.trans hx)
  unfold signalFor at h6
  rw [h4] at h6
  unfold Async.sig at h6; simp only at h6; linarith

/-- **A signal for a wrong rank under the height of `f` is given only on a way outwards that does not go up.**  On a ray or a way home under `Ξ` the leader meets a wrong signal point only for a level above `Ξ`. -/
theorem Way.wrong (h : Way col x l f z) (C : Fix col x y e l) (al : a ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hk : k ≠ rr col a)
    (hs : x l = sig n (palette col).card 0 (x f).2 (x a).1 k) : Out (x l) z (fun _ : Fin n => False) x ∧ z.2 ≤ (x l).2 := by
  obtain ⟨-, c2, -, c4, -⟩ := C.facts al k1 k2 hs
  rcases h with h | ⟨h, -⟩ | ⟨Ξ, q, t, t', hfΞ, h⟩
  · exact h.out c4
  · linarith
  · exact absurd (h.sig C al k1 k2 hs hfΞ).2.2.1 hk

/-- **The next signal on the same way outwards pays**: two different signals, the leader in between only outwards and not up; the level of the second is lower by `cost` at least. -/
theorem lower_next (C : Fix col x y e l) (C' : Fix col x' y' e l) (al : a ≠ l) (bl : b ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card) (hne : ¬ (a = b ∧ k = k')) (hp : p = sig n (palette col).card 0 L (x a).1 k)
    (hq : x' l = sig n (palette col).card 0 Ξ (x' b).1 k') (hR : Rel p (x' l)) : Ξ + cost n (palette col).card (x a).1 k ≤ L := by
  have hlt5 := (C'.facts bl k1' k2' hq).2.2.2.2
  obtain ⟨N, s, N1, hs, hN, hlt, hsig⟩ := SevenOddTwo.sig_form C.ho (C.onc al) (C.fol al) k1 k2
  obtain ⟨M, s', M1, hs', -, hlt', hsig'⟩ := SevenOddTwo.sig_form C'.ho (C'.onc bl) (C'.fol bl) k1' k2'
  obtain ⟨h1, h2, h3⟩ := hR
  have h3 := h3 (by linarith)
  rw [hsig L] at hp
  rw [hsig' Ξ] at hq
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  unfold cost
  rw [hN]
  obtain ⟨U, hU⟩ : ∃ U, U = Real.pi / (n * (palette col).card) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  rw [← hU] at hlt hlt' hp hq ⊢
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have M1' : (1 : ℝ) ≤ M := by exact_mod_cast M1
  have cA : 0 < Real.cos (N * U) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hlt⟩
  have cB : 0 < Real.cos (M * U) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hlt'⟩
  have as : ∀ {s : ℝ}, s = 1 ∨ s = -1 → |s| = 1 := fun h => by rcases h with rfl | rfl <;> simp
  rw [hp, hq] at h1 h2 h3
  simp only at h1 h2 h3
  rw [abs_mul, as hs, abs_mul, as hs', abs_of_pos (by linarith), abs_of_pos (by linarith)] at h3
  have hMN : M ≤ N := by
    by_contra h
    push Not at h
    have : (N : ℝ) < M := by exact_mod_cast h
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := N * U) (y := M * U) (by positivity) (by linarith [Real.pi_pos]) (by nlinarith)
    linarith
  have hMN' : M ≠ N := fun h => by
    subst h
    have hss : s = s' := by
      have h5 : 0 < Real.cos (M * U) / 3 * (Real.cos (M * U) / 3) := by positivity
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; nlinarith)
    have h4 : sig n (palette col).card 0 0 (x a).1 k = sig n (palette col).card 0 0 (x' b).1 k' := by rw [hsig 0, hsig' 0, hss]
    obtain ⟨h5, h6⟩ := sig_dec C.ho (C.onc al) (C.fol al) (C'.onc bl) (C'.fol bl) k1 k2 k1' k2' h4
    rw [← C'.same C bl] at h5
    exact hne ⟨same_col C.hc (C.inn al) (C.inn bl) h5, h6⟩
  have h8 : (M : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : M + 1 ≤ N)
  have h9 : Real.sin (M * U) ≤ Real.sin (N * U - U) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) (by linarith) (by nlinarith)
  linarith

/-! ## Which follower can rise -/

/-- The follower `i` reads a last signal and is below the row of this signal. -/
def Raised (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) : Prop := (x l).1 = 0 ∧ ∃ z M k, LastSig col x l i z M k ∧ (x i).2 ≠ M - k

/-- **Only such a signal raises a follower**; rule W does not. -/
theorem foll_low (C : Fix col x y e l) (hi : i ≠ l) (hW : ¬ Raised col x l i) (hL : Look col x i z) : z.2 ≤ (x i).2 := by
  by_cases hw : ∃ h, WaitAt n (Finset.univ.image x) h
  swap
  · exact foll_le C.ho C.hn C.hc C.hl hi (fun h => h.elim hw hW) hL
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x i).1, 0) → partWay (x i) (t.1, t.2 + (x i).2) β = x i := fun h => by rw [h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨-, h, hW', ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨hno, -⟩⟩
  · rw [stay ht]
  · exact absurd (C.inn hi) hu
  · have h1 := ((SevenSpan.wait_iff hA).1 hW').2 i (C.inn hi)
    have e2 : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * (h - 1 / 10) := by unfold partWay; rw [ht]; simp only; ring
    rw [e2]; nlinarith
  · exact absurd (C.inn hi) hu
  · obtain ⟨h, hW'⟩ := hw
    obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW'
    exact absurd ⟨h - (x i).2, (SevenSpan.wait_iff hA).2 ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hno

/-- **Two other followers that stand on the height of `i`, or on their rows under it, keep `i` from rising.** -/
theorem not_raised (C : Fix col x y e l) (hi : i ≠ l) (al : a ≠ l) (bl : b ≠ l) (ai : a ≠ i) (bi : b ≠ i) (hab : a ≠ b)
    (ha : Gd col x (x i).2 a) (hb : Gd col x (x i).2 b) : ¬ Raised col x l i := by
  rintro ⟨-, z, M, k, S, hne⟩
  have key : ∀ j, j ≠ l → Gd col x (x i).2 j → (x j).2 ≠ M - rr col j := fun j hj hg h => by
    obtain ⟨o1, o2⟩ := S.own
    rcases hg with hg | hg
    · have : k = rr col j := SevenSpanMid.nat_near (by linarith) (by linarith)
      exact hne (by rw [this]; linarith)
    · rw [row_eq] at hg
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
  have col1 : ∀ j, j ≠ l → j ≠ i → Gd col x (x i).2 j → (x j).1 = -(x i).1 := fun j hj hji hg =>
    (SevenSpanMid.abs_cases C.ho C.hn C.hc C.hl hj hi (S.pair hne j hj hji (key j hj hg))).resolve_left hji
  exact hab (same_col C.hc (C.inn al) (C.inn bl) ((col1 a al ai ha).trans (col1 b bl bi hb).symm))

/-! ## Three followers that rest -/

/-- The follower `i` rests on `Ξ`, or it stays within `1/4` below its row for `Ξ`. -/
def Keep (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (i : Fin n) : Prop :=
  (y i = x i ∧ (x i).2 = Ξ) ∨ ((rowOf col Ξ i - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ rowOf col Ξ i) ∧ rowOf col Ξ i - 1 / 4 ≤ (y i).2 ∧ (y i).2 ≤ rowOf col Ξ i)

/-- `A` holds for at least three robots, all followers. -/
structure Trio (l : Fin n) (A : Fin n → Prop) : Prop where
  foll : ∀ a, A a → a ≠ l
  more : ∀ i, ∃ a b, A a ∧ A b ∧ a ≠ i ∧ b ≠ i ∧ a ≠ b

theorem Trio.of {a b c : Fin n} (ha : a ≠ l) (hb : b ≠ l) (hc : c ≠ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Trio l fun j => j = a ∨ j = b ∨ j = c := by
  refine ⟨fun j hj => by rcases hj with rfl | rfl | rfl <;> assumption, fun i => ?_⟩
  by_cases h1 : a = i
  · exact ⟨b, c, .inr (.inl rfl), .inr (.inr rfl), fun h => hab (h1.trans h.symm), fun h => hac (h1.trans h.symm), hbc⟩
  by_cases h3 : b = i
  · exact ⟨a, c, .inl rfl, .inr (.inr rfl), h1, fun h => hbc (h3.trans h.symm), hac⟩
  · exact ⟨a, b, .inl rfl, .inr (.inl rfl), h1, h3, hab⟩

theorem gap (p q : ℕ) : (p : ℝ) + 1 ≤ q ∨ (p : ℝ) = q ∨ (q : ℝ) + 1 ≤ p := by
  rcases lt_trichotomy p q with h | h | h
  · exact .inl (by exact_mod_cast h)
  · exact .inr (.inl (by exact_mod_cast h))
  · exact .inr (.inr (by exact_mod_cast h))

/-- **A last signal of the leader at `(0, Ξ)`** moves none of three such followers away from `Ξ` or from the quarter below its row. -/
theorem keep_last {A : Fin n → Prop} {M : ℝ} (C : Fix col x y e l) (T : Trio l A) (hK : ∀ a, A a → Keep col x y Ξ a) (hx : x l = (0, Ξ)) (hi : A i)
    (S : LastSig col x l i z M k) : ((x i).2 = Ξ → z = x i) ∧
      (rowOf col Ξ i - 1 / 4 ≤ (x i).2 → (x i).2 ≤ rowOf col Ξ i → rowOf col Ξ i - 1 / 4 ≤ z.2 ∧ z.2 ≤ rowOf col Ξ i) := by
  have il := T.foll i hi
  obtain ⟨o1, o2⟩ := S.own
  obtain ⟨n1, n2⟩ := S.new
  have hl2 : (x l).2 = Ξ := by rw [hx]
  have up : (x i).2 ≠ M - k → ∃ g, (x g).2 = M - rr col g ∧ ((x g).2 = Ξ ∨ (Ξ - rr col g - 1 / 2 - 1 / 4 ≤ (x g).2 ∧ (x g).2 ≤ Ξ - rr col g - 1 / 2)) := fun hne => by
    obtain ⟨a, b, ha, hb, ai, bi, hab⟩ := T.more i
    have pl : ∀ g, A g → (x g).2 = Ξ ∨ (Ξ - rr col g - 1 / 2 - 1 / 4 ≤ (x g).2 ∧ (x g).2 ≤ Ξ - rr col g - 1 / 2) := fun g hg => by
      rcases hK g hg with h | h
      · exact .inl h.2
      · right; have := h.1; rwa [row_eq] at this
    by_contra hno
    push Not at hno
    have col1 : ∀ j, A j → j ≠ i → (x j).1 = -(x i).1 := fun j hj hji =>
      (SevenSpanMid.abs_cases C.ho C.hn C.hc C.hl (T.foll j hj) il (S.pair hne j (T.foll j hj) hji fun h => by
        rcases pl j hj with h' | h'
        · exact (hno j h).1 h'
        · exact absurd h'.2 (not_le.2 ((hno j h).2 h'.1)))).resolve_left hji
    exact hab (same_col C.hc (C.inn (T.foll a ha)) (C.inn (T.foll b hb)) ((col1 a ha ai).trans (col1 b hb bi).symm))
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast S.k1
  have r0 := rr_one col i
  constructor
  · intro h
    refine Prod.ext S.side ?_
    rcases lt_trichotomy z.2 (x i).2 with h1 | h1 | h1
    · exfalso
      obtain ⟨-, -, -, h3 | ⟨k₀, -, h3, h4⟩⟩ := S.down h1
      · linarith
      · rcases gap k₀ k with h5 | h5 | h5
        · linarith
        · exact h3 (by exact_mod_cast h5)
        · linarith
    · exact h1
    · exfalso
      obtain ⟨g, h3, h4 | h4⟩ := up fun h5 => by linarith
      · rcases gap (rr col g) k with h5 | h5 | h5 <;> linarith
      · linarith
  · intro h h'
    rw [row_eq] at h h' ⊢
    rcases lt_trichotomy z.2 (x i).2 with h1 | h1 | h1
    · refine ⟨?_, by linarith⟩
      obtain ⟨-, -, -, h3 | ⟨k₀, -, h3, h4⟩⟩ := S.down h1
      · rcases gap (rr col i) k with h5 | h5 | h5 <;> linarith
      · exfalso
        have := gap (k₀ + rr col i) k
        push_cast at this
        rcases this with h5 | h5 | h5 <;> linarith
    · rw [h1]; exact ⟨h, h'⟩
    · refine ⟨by linarith, ?_⟩
      obtain ⟨g, h3, h4 | h4⟩ := up fun h5 => by linarith
      · exfalso
        have := gap (rr col g + rr col i) k
        push_cast at this
        rcases this with h5 | h5 | h5 <;> linarith
      · rcases gap (rr col i) k with h5 | h5 | h5 <;> linarith

/-- The way of the leader under `Ξ`: on the home line, or on a ray outwards, or home on a ray, and then it is not on the signal point of a follower of `A` that is still on `Ξ`. -/
def Under (col : Fin n → Fin m) (A : Fin n → Prop) (x : Fin n → ℝ × ℝ) (l : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) : Prop :=
  Line x l z Ξ ∨ ∃ q t t', Ray col x l z Ξ q t t' ∧ (t ≤ t' ∨ (t' ≤ t ∧ ∀ j, A j → (x j).2 = Ξ → x l ≠ signalFor col x 0 Ξ j))

/-- **One leg of the leader under `Ξ` while the followers of `A` keep `Ξ`**: it holds the right signal of a follower; or the followers of `A` are kept, and it is under way. -/
def Leg (col : Fin n → Fin m) (A : Fin n → Prop) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Ξ : ℝ) : Prop :=
  (y l = x l ∧ ∃ q, q ≠ l ∧ x l = signalFor col x 0 Ξ q) ∨ ((∀ a, A a → Keep col x y Ξ a) ∧ Under col A x l (y l) Ξ)

/-- **Under kept followers the leader meets only right signals under `Ξ`**, at the end of a ray. -/
theorem Under.right {A : Fin n → Prop} (h : Under col A x l z Ξ) (C : Fix col x y e l) (T : Trio l A) (hK : ∀ a, A a → Keep col x y Ξ a) (al : a ≠ l)
    (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 L (x a).1 k) (hg : ∀ j, j ≠ l → j ≠ a → Gd col x L j) :
    ∃ t', Ray col x l z Ξ a 1 t' ∧ k = rr col a ∧ L = Ξ ∧ (1 ≤ t' ∨ (A a → (x a).2 ≠ Ξ)) := by
  obtain ⟨-, c2, c3, -, -⟩ := C.facts al k1 k2 hs
  obtain ⟨g, -, hAg, -, ga, -, -⟩ := T.more a
  have r0 := rr_one col g
  have hb : Ξ - 1 / 3 ≤ (x l).2 ∧ (x l).2 ≤ Ξ + 1 / 10 := by
    rcases h with ⟨d, σ, τ, hd, s0, s1, -, -, hx, -⟩ | ⟨q, t, t', hR, -⟩
    · rw [hx]; constructor <;> simp only <;> nlinarith [abs_nonneg d, mul_nonneg s0 (abs_nonneg d)]
    · have := C.ray hR.ql hR.t0 hR.t1 hR.at_x
      exact ⟨this.2.1, by linarith [this.2.2.1]⟩
  have hL : L ≤ Ξ := by
    have h1 := hg g (T.foll g hAg) ga
    unfold Gd at h1
    rw [row_eq] at h1
    rcases hK g hAg with ⟨-, h3⟩ | ⟨⟨h3, h4⟩, -⟩
    · rcases h1 with h1 | h1 <;> linarith
    · rw [row_eq] at h3 h4
      rcases h1 with h1 | h1 <;> linarith
  rcases h with h | ⟨q, t, t', hR, hm⟩
  · linarith [h.high.1]
  obtain ⟨rfl, rfl, h5, h6⟩ := hR.sig C al k1 k2 hs hL
  refine ⟨t', hR, h5, h6, hm.imp id fun h hA h' => h.2 a hA h' ?_⟩
  have := hR.at_x
  rwa [way_end] at this

/-- **A wrong signal is not met on such a leg.** -/
theorem Leg.no_wrong {A : Fin n → Prop} (h : Leg col A x y l Ξ) (C : Fix col x y e l) (T : Trio l A) (al : a ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hk : k ≠ rr col a) (hs : x l = sig n (palette col).card 0 L (x a).1 k) (hg : ∀ j, j ≠ l → j ≠ a → Gd col x L j) : False := by
  rcases h with ⟨-, q, hq, h⟩ | ⟨hK, h⟩
  · obtain ⟨rfl, h4⟩ := C.dec al hq k1 k2 (rk_pos (mem_palette col q)) (rk_le _ _) hs h
    exact hk h4
  · obtain ⟨-, -, h, -⟩ := h.right C T hK al k1 k2 hs hg
    exact hk h

/-- **A move keeps the leg.** -/
theorem Leg.move {A : Fin n → Prop} (h : Leg col A x y l Ξ) (C : Fix col x y e l) (C' : Fix col x' y' e l) (T : Trio l A) (hm : Mv x y x') (hy : y' = y) :
    Leg col A x' y' l Ξ := by
  subst hy
  have sg : ∀ q, q ≠ l → signalFor col x' 0 Ξ q = signalFor col x 0 Ξ q := fun q hq => by unfold signalFor; rw [C.same C' hq]
  obtain ⟨β, b0, b1, hl⟩ := hm l
  rcases h with ⟨h, q, hq, h'⟩ | ⟨hK, h⟩
  · have e : x' l = x l := SevenSpanMid.Mv.fix hm h
    exact .inl ⟨by rw [e, h], q, hq, by rw [e, sg q hq, h']⟩
  have hK' : ∀ a, A a → Keep col x' y' Ξ a ∧ ((x' a).2 = Ξ → (x a).2 = Ξ) := fun a ha => by
    rcases hK a ha with ⟨h1, h3⟩ | ⟨⟨h1, h3⟩, h4, h5⟩
    · have e : x' a = x a := SevenSpanMid.Mv.fix hm h1
      exact ⟨.inl ⟨by rw [e, h1], by rw [e, h3]⟩, fun _ => h3⟩
    · have h6 := SevenSpanMid.Mv.le hm h3 h5
      refine ⟨.inr ⟨⟨SevenSpanMid.Mv.ge hm h1 h4, h6⟩, h4, h5⟩, fun h => ?_⟩
      rw [h, row_eq] at h6; linarith [rr_one col a]
  refine .inr ⟨fun a ha => (hK' a ha).1, ?_⟩
  rcases h with ⟨d, σ, τ, hd, s0, s1, t0, t1, hx, hz⟩ | ⟨q, t, t', hR, hmo⟩
  · refine .inl ⟨d, σ + β * (τ - σ), τ, hd, by nlinarith, by nlinarith, t0, t1, ?_, hz⟩
    rw [hl, hx, hz]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · refine .inr ⟨q, _, t', hR.move C C' b0 b1 hl, ?_⟩
    rcases hmo with h | ⟨h, h'⟩
    · exact .inl (by nlinarith)
    refine .inr ⟨by nlinarith, fun j hj h1 h3 => ?_⟩
    have jl := T.foll j hj
    have h4 := ray_rad C' hR.ql (hR.move C C' b0 b1 hl).at_x
    have h5 : rad Ξ (x' l) = 1 / 9 := (C'.facts jl (rk_pos (mem_palette col j)) (rk_le _ _) h3).1
    have t0 := hR.t0
    have t1 := hR.t1
    have s0 := hR.s0
    have m0 : 0 ≤ t + β * (t' - t) := by nlinarith
    have m1 : t + β * (t' - t) ≤ t := by nlinarith
    have e1 : t + β * (t' - t) = 1 := by nlinarith
    have e2 : t = 1 := by linarith
    refine h' j hj ((hK' j hj).2 h1) ?_
    rw [← sg j jl, ← h3, (hR.move C C' b0 b1 hl).at_x, hR.at_x, e1, sg q hR.ql, e2]

/-- **A *Look* of a follower keeps the leg.** -/
theorem Leg.look {A : Fin n → Prop} (h : Leg col A x y l Ξ) (C : Fix col x y e l) (T : Trio l A) (il : i ≠ l) (yi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hL : Look col x i (y' i)) : Leg col A x y' l Ξ := by
  have hyl : y' l = y l := hy l fun h => il h.symm
  rcases h with h | ⟨hK, h⟩
  · exact .inl ⟨by rw [hyl]; exact h.1, h.2⟩
  have keep : (A i → Keep col x y' Ξ i) → Leg col A x y' l Ξ := fun hi => .inr ⟨fun a ha => by
    by_cases hai : a = i
    · subst hai; exact hi ha
    · have := hK a ha
      unfold Keep at this ⊢
      rwa [hy a hai], by rw [hyl]; exact h⟩
  by_cases hi : A i
  swap
  · exact keep fun h => absurd h hi
  have same : y' i = x i → Leg col A x y' l Ξ := fun he => keep fun ha => by
    have := hK i ha
    unfold Keep at this ⊢
    rw [he]; rwa [yi] at this
  by_cases hw : ∃ h, WaitAt n (Finset.univ.image x) h
  · obtain ⟨H, hw⟩ := hw
    obtain ⟨w1, w3⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hw
    obtain ⟨w1, w2⟩ := w1 0 l C.hl
    rw [offs_mid] at w1
    have hH : H = Ξ + 1 / 10 := by
      rcases h with ⟨d, σ, τ, hd, s0, s1, -, -, hx, -⟩ | ⟨q, t, t', hR, -⟩
      · rw [hx] at w1 w2
        simp only at w1 w2
        rw [abs_mul, abs_of_nonneg s0] at w1
        linarith
      · linarith [(C.ray hR.ql hR.t0 hR.t1 hR.at_x).2.2.2]
    have hxi := w3 i (C.inn il)
    have hiΞ : (x i).2 = Ξ := by
      rcases hK i hi with h | h
      · exact h.2
      · have := h.1.2; rw [row_eq] at this; linarith [rr_one col i]
    obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, hz⟩ := hL
    have hA := SevenSpan.pts_iff hQ
    have stay : t = ((x i).1, 0) → y' i = x i := fun h => by rw [hz, h]; exact SevenSpan.way_self (x i) β
    rcases hs with ⟨-, H', -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨-, h', hW', ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨hno, -⟩⟩
    · exact same (stay ht)
    · exact absurd (C.inn il) hu
    · have := (((SevenSpan.wait_iff hA).1 hW').1 0 l C.hl).2
      exact same (stay (by rw [ht]; exact Prod.ext rfl (by simp only; linarith)))
    · exact absurd (C.inn il) hu
    · exact absurd ⟨H - (x i).2, (SevenSpan.wait_iff hA).2 ⟨fun b j hj => ⟨(((SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hw).1 b j hj).1, by
        linarith [(((SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hw).1 b j hj).2]⟩, fun j hj => by linarith [w3 j hj]⟩⟩ hno
  by_cases h0 : (x l).1 = 0
  · have hx : x l = (0, Ξ) := by
      refine Prod.ext h0 ?_
      rcases h with ⟨d, σ, τ, hd, s0, s1, -, -, hx, -⟩ | ⟨q, t, t', hR, -⟩
      · rw [hx] at h0 ⊢
        simp only at h0 ⊢
        have : σ * |d| = 0 := by rw [← abs_of_nonneg s0, ← abs_mul, h0, abs_zero]
        rw [this]; ring
      · have h1 := (C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) hR.ql (rk_pos (mem_palette col q)) (rk_le _ _) rfl).2.2.2.1
        have h3 := hR.at_x
        have h4 : t = 0 := by
          have : (x l).1 = t * (signalFor col x 0 Ξ q).1 := by rw [h3]; unfold onWay; simp only; ring
          rw [h0] at this
          exact (mul_eq_zero.1 this.symm).resolve_right h1
        rw [h3, h4, way_mid]
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 il hw hL with he | ⟨M, k, S⟩
    · exact same he
    obtain ⟨k1, k2⟩ := keep_last C T hK hx hi S
    rcases hK i hi with ⟨-, h1⟩ | ⟨⟨h1, h3⟩, -⟩
    · exact same (k1 h1)
    · exact keep fun _ => .inr ⟨⟨h1, h3⟩, k2 h1 h3⟩
  · rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 il hw hL with he | ⟨L, k, k1, k2, h1, h3, h4, h5, -, h6, h7⟩
    · exact same he
    obtain ⟨t', hR, rfl, rfl, hm⟩ := h.right C T hK il k1 k2 h1 h3
    have hx := hR.at_x
    rw [way_end] at hx
    rcases hm with hm | hm
    · refine .inl ⟨?_, i, il, hx⟩
      have : t' = 1 := le_antisymm hR.s1 hm
      rw [hyl, hR.at_z, this, way_end, hx]
    · rcases hK i hi with ⟨-, h8⟩ | ⟨⟨h8, h9⟩, -⟩
      · exact absurd h8 (hm hi)
      · exact keep fun _ => .inr ⟨⟨h8, h9⟩, by unfold rowOf at h8 h9 ⊢; exact ⟨by linarith, h7.trans h9⟩⟩

/-- **The *Look* of the leader starts a free way or such a leg**, if the followers of `A` rest. -/
theorem lead_leg {A : Fin n → Prop} (C : Fix col x y e l) (T : Trio l A) (hA : ∀ a, A a → y' a = x a) (hT : Turn col x l ρ (y' l)) :
    Free x l (y' l) ∨ ∃ Ξ, Leg col A x y' l Ξ := by
  rcases lead_kind C hT with h | ⟨Ξ, hg, h⟩
  · exact .inl h
  refine .inr ⟨Ξ, .inr ⟨fun a ha => ?_, h.imp id fun ⟨q, t, t', hR, hm⟩ => ⟨q, t, t', hR, hm.imp id fun ⟨h1, h3⟩ => ⟨h1, fun j hj h4 h5 => ?_⟩⟩⟩⟩
  · rcases hg a (T.foll a ha) with h | h
    · exact .inl ⟨hA a ha, h⟩
    · exact .inr ⟨⟨by linarith, h.le⟩, by rw [hA a ha]; exact ⟨by linarith, h.le⟩⟩
  · have := h3 j (T.foll j hj) h5
    rw [h4, row_eq] at this
    linarith [rr_one col j]

end grid

/-! ## In a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l a b f : Fin w.1.n} {s t u v k k' T : ℕ} {B : ℝ}

/-- **A follower that reads no last signal from below does not rise.** -/
theorem stays_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hf : f ≠ l) (h0 : (tgt r α c s f).2 ≤ (plc r α c s f).2) (st : s ≤ t) :
    (∀ v, s ≤ v → v < t → r.Looks v f → ¬ Raised w.1.col (plc r α c v) l f) →
    ∀ u, s ≤ u → u ≤ t → (plc r α c t f).2 ≤ (plc r α c u f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2 := by
  induction t, st using Nat.le_induction with
  | base => intro _ u u1 u2; obtain rfl : u = s := by omega
            exact ⟨le_rfl, h0⟩
  | succ t st ih =>
    intro hW u u1 u2
    obtain ⟨hS, F⟩ := C t st
    have ih := ih fun v v1 v2 => hW v v1 (by omega)
    have h1 := (ih t st le_rfl).2
    have key : (plc r α c (t + 1) f).2 ≤ (plc r α c t f).2 ∧ (tgt r α c (t + 1) f).2 ≤ (plc r α c (t + 1) f).2 := by
      rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, -, h3, h4, hT⟩
      · obtain ⟨β, b0, b1, hx⟩ := hm f
        have e2 : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [hx]; rfl
        rw [e1, e2]; constructor <;> nlinarith
      · rw [h3]
        refine ⟨le_rfl, ?_⟩
        by_cases h : tgt r α c (t + 1) f = tgt r α c t f
        · rw [h]; exact h1
        have hi : i = f := by by_contra hi; exact h (h4 f fun h => hi h.symm)
        subst hi
        obtain ⟨Q, σ, β, s', hσ, hQ, hs, b0, b1, hz, -⟩ := hT
        exact foll_low F hf (hW t st (by omega) (SevenMixed.looks_of_change hr fun h' => h (by unfold tgt shape; rw [h']))) ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩
    refine ⟨?_, key.2⟩
    rcases u2.eq_or_lt with h | h
    · rw [h]
    · exact key.1.trans (ih u u1 (by omega)).1

/-- **The way of the leader, as long as `f` does not rise.** -/
theorem way_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hf : f ≠ l) (h0 : (tgt r α c s f).2 ≤ (plc r α c s f).2)
    (hw : Way w.1.col (plc r α c s) l f (tgt r α c s l)) (st : s ≤ t) :
    (∀ v, s ≤ v → v < t → r.Looks v f → ¬ Raised w.1.col (plc r α c v) l f) → Way w.1.col (plc r α c t) l f (tgt r α c t l) := by
  induction t, st using Nat.le_induction with
  | base => exact fun _ => hw
  | succ t st ih =>
    intro hW
    have ih := ih fun v v1 v2 => hW v v1 (by omega)
    obtain ⟨hS, F⟩ := C t st
    rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, -, h3, h4, hT⟩
    · obtain ⟨β, b0, b1, hx⟩ := hm l
      rw [e1]
      exact ih.move F (C (t + 1) (by omega)).2 b0 b1 hx (stays_low hδ hr hn h2 C hf h0 (by omega) hW t st (by omega)).1
    · rw [h3]
      by_cases hi : i = l
      · subst hi; exact way_look F hf hT
      · rw [h4 l fun h => hi h.symm]; exact ih

/-- **A wrong signal under the height of `f`**: at the time `u` the leader is on the signal point of `a` for the rank `k`, not the rank of `a`, under the height of the follower `f`. -/
structure Call (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l f a : Fin w.1.n) (k u : ℕ) : Prop where
  al : a ≠ l
  k1 : 1 ≤ k
  k2 : k ≤ (palette w.1.col).card
  wrong : k ≠ rr w.1.col a
  at_sig : plc r α c u l = sig w.1.n (palette w.1.col).card 0 (plc r α c u f).2 (plc r α c u a).1 k

/-- **The price at the next *Look* from the places of a service or of a homecoming**, without a hypothesis on the way of the leader at the call. -/
theorem Call.pays_back (H : Call r α c l f a k u) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ u, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hf : f ≠ l) (h0 : (tgt r α c u f).2 ≤ (plc r α c u f).2)
    (hw : Way w.1.col (plc r α c u) l f (tgt r α c u l)) (uv : u ≤ v) (hW : ∀ t, u ≤ t → t < v → r.Looks t f → ¬ Raised w.1.col (plc r α c t) l f)
    (hB : ∃ t, u ≤ t ∧ t ≤ v ∧ r.Looks t l ∧ Back w.1.col (plc r α c t) l) :
    (plc r α c v f).2 + cost w.1.n (palette w.1.col).card (plc r α c u a).1 k ≤ (plc r α c u f).2 := by
  obtain ⟨t1, t2, t3, t4⟩ := Nat.find_spec hB
  have hmin := fun t (ht : t < Nat.find hB) => Nat.find_min hB ht
  obtain ⟨o1, o2⟩ := hw.wrong (C u le_rfl).2 H.al H.k1 H.k2 H.wrong H.at_sig
  have P : Paid r α c l f a k (plc r α c u f).2 u (Nat.find hB) := ⟨H.al, H.k1, H.k2, H.wrong, H.at_sig, o1, o2, rfl, t1, fun t h1 h3 h4 h5 =>
    hmin t h3 ⟨h1, by omega, h4, h5⟩, t4⟩
  have h3 := P.pays hδ hr hn h2 C hf
  have h4 := (stays_low hδ hr hn h2 C hf h0 uv hW _ t1 t2).1
  linarith

/-- **The price at the next wrong signal**, for another follower or another rank: no matter if the leader comes back in between or not. -/
theorem Call.pays_next (H : Call r α c l f a k u) (H' : Call r α c l f b k' v) (hne : ¬ (a = b ∧ k = k')) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r)
    (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (C : ∀ t ≥ u, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hf : f ≠ l)
    (h0 : (tgt r α c u f).2 ≤ (plc r α c u f).2) (hw : Way w.1.col (plc r α c u) l f (tgt r α c u l)) (uv : u ≤ v)
    (hW : ∀ t, u ≤ t → t < v → r.Looks t f → ¬ Raised w.1.col (plc r α c t) l f) :
    (plc r α c v f).2 + cost w.1.n (palette w.1.col).card (plc r α c u a).1 k ≤ (plc r α c u f).2 := by
  by_cases hB : ∃ t, u ≤ t ∧ t ≤ v ∧ r.Looks t l ∧ Back w.1.col (plc r α c t) l
  · exact H.pays_back hδ hr hn h2 C hf h0 hw uv hW hB
  obtain ⟨o1, o2⟩ := hw.wrong (C u le_rfl).2 H.al H.k1 H.k2 H.wrong H.at_sig
  have hR := (outwards hδ hr hn h2 C o1 o2 uv fun t h1 h3 h4 h5 => hB ⟨t, h1, h3.le, h4, h5⟩).1
  exact lower_next (C u le_rfl).2 (C v uv).2 H.al H'.al H.k1 H.k2 H'.k1 H'.k2 hne H.at_sig H'.at_sig hR

/-- **`M` wrong signals under the height of the follower `f`**, between the times `s` and `T`, each for another robot or rank than the one before.  `f` reads no last signal from below, and it is not lower than `B` at the end.
**No hypothesis on the leader after the time `s`.** -/
structure Calls (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l f : Fin w.1.n) (B : ℝ) (s T M : ℕ) (a : ℕ → Fin w.1.n) (k u : ℕ → ℕ) : Prop where
  foll : f ≠ l
  start : (tgt r α c s f).2 ≤ (plc r α c s f).2
  way : Way w.1.col (plc r α c s) l f (tgt r α c s l)
  calm : ∀ v, s ≤ v → v < T → r.Looks v f → ¬ Raised w.1.col (plc r α c v) l f
  call : ∀ i < M, s ≤ u i ∧ u i ≤ T ∧ Call r α c l f (a i) (k i) (u i)
  next : ∀ i, i + 1 < M → u i ≤ u (i + 1) ∧ ¬ (a i = a (i + 1) ∧ k i = k (i + 1))
  low : B ≤ (plc r α c T f).2

variable {M : ℕ} {a' : ℕ → Fin w.1.n} {k₁ u' : ℕ → ℕ}

/-- The state of `f` and of the leader at any time. -/
theorem Calls.state (H : Calls r α c l f B s T M a' k₁ u') (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (st : s ≤ t) (tT : t ≤ T) :
    (∀ v, s ≤ v → v ≤ t → (plc r α c t f).2 ≤ (plc r α c v f).2) ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2 ∧ Way w.1.col (plc r α c t) l f (tgt r α c t l) := by
  have hW : ∀ v, s ≤ v → v < t → r.Looks v f → ¬ Raised w.1.col (plc r α c v) l f := fun v h1 h3 => H.calm v h1 (by omega)
  have h1 := stays_low hδ hr hn h2 C H.foll H.start st hW
  exact ⟨fun v v1 v2 => (h1 v v1 v2).1, (h1 t st le_rfl).2, way_run hδ hr hn h2 C H.foll H.start H.way st hW⟩

/-- **The budget up to the last signal**: the costs of all signals before the last one are at most the height that `f` has lost at the last one. -/
theorem Calls.sum_at (H : Calls r α c l f B s T (M + 1) a' k₁ u') (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) :
    ∑ i ∈ Finset.range M, cost w.1.n (palette w.1.col).card (plc r α c (u' i) (a' i)).1 (k₁ i) ≤ (plc r α c s f).2 - (plc r α c (u' M) f).2 := by
  have key : ∀ N, N ≤ M → ∑ i ∈ Finset.range N, cost w.1.n (palette w.1.col).card (plc r α c (u' i) (a' i)).1 (k₁ i) ≤ (plc r α c s f).2 - (plc r α c (u' N) f).2 := by
    intro N
    induction N with
    | zero =>
      intro _
      obtain ⟨p1, p2, -⟩ := H.call 0 (by omega)
      have := (H.state hδ hr hn h2 C p1 p2).1 s le_rfl p1
      simp only [Finset.range_zero, Finset.sum_empty]; linarith
    | succ N ih =>
      intro hN
      obtain ⟨p1, p2, P⟩ := H.call N (by omega)
      obtain ⟨q1, q2, P'⟩ := H.call (N + 1) (by omega)
      obtain ⟨n1, n2⟩ := H.next N (by omega)
      obtain ⟨-, s1, s2⟩ := H.state hδ hr hn h2 C p1 p2
      have h3 := P.pays_next P' n2 hδ hr hn h2 (fun t ht => C t (p1.trans ht)) H.foll s1 s2 n1 fun t t1 t2 => H.calm t (p1.trans t1) (by omega)
      have h4 := ih (by omega)
      rw [Finset.sum_range_succ]
      linarith
  exact key M le_rfl

/-- **The budget**: the costs of all wrong signals but the last one together are at most the height that `f` has at the start above `B`. -/
theorem Calls.sum_le (H : Calls r α c l f B s T (M + 1) a' k₁ u') (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) :
    ∑ i ∈ Finset.range M, cost w.1.n (palette w.1.col).card (plc r α c (u' i) (a' i)).1 (k₁ i) ≤ (plc r α c s f).2 - B := by
  obtain ⟨p1, p2, -⟩ := H.call M (by omega)
  have := (H.state hδ hr hn h2 C (p1.trans p2) le_rfl).1 (u' M) p1 p2
  linarith [H.sum_at hδ hr hn h2 C, H.low]

/-- **If the leader comes back after the last signal, this one is paid too.** -/
theorem Calls.sum_back (H : Calls r α c l f B s T (M + 1) a' k₁ u') (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hB : ∃ t, u' M ≤ t ∧ t ≤ T ∧ r.Looks t l ∧ Back w.1.col (plc r α c t) l) :
    ∑ i ∈ Finset.range (M + 1), cost w.1.n (palette w.1.col).card (plc r α c (u' i) (a' i)).1 (k₁ i) ≤ (plc r α c s f).2 - B := by
  obtain ⟨p1, p2, P⟩ := H.call M (by omega)
  obtain ⟨-, s1, s2⟩ := H.state hδ hr hn h2 C p1 p2
  have h3 := P.pays_back hδ hr hn h2 (fun t ht => C t (p1.trans ht)) H.foll s1 s2 p2 (fun t t1 t2 => H.calm t (p1.trans t1) t2) hB
  rw [Finset.sum_range_succ]
  linarith [H.sum_at hδ hr hn h2 C, H.low]

/-! ## Any wrong signal -/

/-- **A wrong signal is given on a way outwards that does not go up, or at most two followers rested when the leader looked last**: any odd `n ≥ 5`, any number of colours, no hypothesis on the heights or on last signals.
The leader *Looks* at the time `s` and not again before `u`; at the time `u` it is on the signal point of `a` for the rank `k`, not the rank of `a`, under the level `L`, and all other followers are good for `L`. -/
theorem rest_out (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) {A : Fin w.1.n → Prop} (T : Trio l A)
    (hs : r.Looks s l) (hA : ∀ a, A a → tgt r α c s a = plc r α c s a) (su : s < u) (hno : ∀ t, s < t → t < u → ¬ r.Looks t l) {L : ℝ} (al : a ≠ l)
    (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card) (hk : k ≠ rr w.1.col a) (hsig : plc r α c u l = sig w.1.n (palette w.1.col).card 0 L (plc r α c u a).1 k)
    (hg : ∀ j, j ≠ l → j ≠ a → Gd w.1.col (plc r α c u) L j) :
    Out (plc r α c u l) (tgt r α c u l) (fun _ : Fin w.1.n => False) (plc r α c u) ∧ (tgt r α c u l).2 ≤ (plc r α c u l).2 := by
  have key : ∀ t, s + 1 ≤ t → t ≤ u → Free (plc r α c t) l (tgt r α c t l) ∨ ∃ Ξ, Leg w.1.col A (plc r α c t) (tgt r α c t) l Ξ := by
    intro t st
    induction t, st using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨hS, F⟩ := C s le_rfl
      obtain ⟨hl, hT⟩ := SevenOddHeld.look_turn hδ hr hn h2 hS hs
      rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, -, h3, h4, -⟩
      · have hA' : ∀ a, A a → tgt r α c (s + 1) a = plc r α c s a := fun a ha => by rw [e1]; exact hA a ha
        obtain ⟨β, b0, b1, hx⟩ := hm l
        rcases lead_leg F T hA' hT with h | ⟨Ξ, h⟩
        · exact .inl (h.move b0 b1 (by rw [e1]; exact hx))
        · have F' := (C (s + 1) (by omega)).2
          exact .inr ⟨Ξ, h.move ⟨F.ho, F.hn, F.h2, F.tw, F.hc, F'.hy, F.hl⟩ F' T (by rw [e1]; exact hm) rfl⟩
      · by_cases hi : i = l
        · subst hi
          rw [h3]
          exact lead_leg F T (fun a ha => by rw [h4 a (T.foll a ha)]; exact hA a ha) hT
        · left
          rw [h3, h4 l fun h => hi h.symm, hl]
          by_cases h0 : (plc r α c s l).1 = 0
          · exact .inl ⟨h0, .inr rfl⟩
          · exact .inr ⟨Out.self h0, le_rfl⟩
    | succ t st ih =>
      intro tu
      obtain ⟨hS, F⟩ := C t (by omega)
      have F' := (C (t + 1) (by omega)).2
      rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, h1, h3, h4, hT⟩
      · obtain ⟨β, b0, b1, hx⟩ := hm l
        rcases ih (by omega) with h | ⟨Ξ, h⟩
        · left; rw [e1]; exact h.move b0 b1 hx
        · exact .inr ⟨Ξ, h.move F F' T hm e1⟩
      · by_cases hi : i = l
        · subst hi
          have he : tgt r α c (t + 1) i = tgt r α c t i := by
            by_contra h
            exact hno t (by omega) (by omega) (SevenMixed.looks_of_change hr fun h' => h (by unfold tgt shape; rw [h']))
          have he : tgt r α c (t + 1) = tgt r α c t := funext fun j => by
            by_cases hj : j = i
            · rw [hj, he]
            · exact h4 j hj
          rw [h3, he]
          exact ih (by omega)
        · rw [h3]
          rcases ih (by omega) with h | ⟨Ξ, h⟩
          · left; rw [h4 l fun h => hi h.symm]; exact h
          · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
            exact .inr ⟨Ξ, h.look F T hi h1 h4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩⟩
  have F := (C u su.le).2
  rcases key u su le_rfl with h | ⟨Ξ, h⟩
  · exact h.out (F.facts al k1 k2 hsig).2.2.2.1
  · exact (h.no_wrong F T al k1 k2 hk hsig hg).elim

/-! ## Seven robots -/

/-- **Three different followers cost more than `1/10`**, seven robots and two colours. -/
theorem Calls.three (H : Calls r α c l f B s T M a' k₁ u') (h7 : w.1.n = 7) (hκ : (palette w.1.col).card = 2) (hM : 3 ≤ M) (hk : ∀ i < 3, k₁ i = 2)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (h01 : a' 0 ≠ a' 1) (h02 : a' 0 ≠ a' 2) (h12 : a' 1 ≠ a' 2) :
    1 / 10 < ∑ i ∈ Finset.range 3, cost w.1.n (palette w.1.col).card (plc r α c (u' i) (a' i)).1 (k₁ i) := by
  have D : ∀ i < 3, Fix w.1.col (plc r α c (u' i)) (tgt r α c (u' i)) e l := fun i hi => (C _ (H.call i (by omega)).1).2
  have al : ∀ i < 3, a' i ≠ l := fun i hi => (H.call i (by omega)).2.2.al
  have co : ∀ i (hi : i < 3), OnCol w.1.n (plc r α c (u' i) (a' i)).1 ∧ Foll w.1.n (plc r α c (u' i) (a' i)).1 := fun i hi => ⟨(D i hi).onc (al i hi), (D i hi).fol (al i hi)⟩
  have ne : ∀ i j (hi : i < 3) (hj : j < 3), a' i ≠ a' j → (plc r α c (u' i) (a' i)).1 ≠ (plc r α c (u' j) (a' j)).1 := fun i j hi hj h h' => by
    rw [← (D i hi).same (D j hj) (al i hi)] at h'
    exact h (same_col (D j hj).hc ((D j hj).inn (al i hi)) ((D j hj).inn (al j hj)) h')
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hk 0 (by omega), hk 1 (by omega), hk 2 (by omega)]
  exact three_cost h7 hκ (co 0 (by omega)) (co 1 (by omega)) (co 2 (by omega)) (ne 0 1 (by omega) (by omega) h01) (ne 0 2 (by omega) (by omega) h02) (ne 1 2 (by omega) (by omega) h12)

/-- **A new target below the right row**: at the time `u` the follower `a` gets a new target that is below its row under the height of `f`; the leader is off the middle column and at most `1` above `f`, and the state is not that of
rule W.  So last signals, given with the leader on the middle column, are left out. -/
structure Low (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l f a : Fin w.1.n) (u : ℕ) : Prop where
  al : a ≠ l
  fa : f ≠ a
  new : tgt r α c (u + 1) a ≠ plc r α c u a
  look : r.Looks u a
  low : (tgt r α c (u + 1) a).2 < rowOf w.1.col (plc r α c u f).2 a
  off : (plc r α c u l).1 ≠ 0
  near : (plc r α c u l).2 ≤ (plc r α c u f).2 + 1
  calm : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c u)) h

/-- **Such a target comes from a wrong signal**; with two colours, from a signal for the second rank to a follower of the first. -/
theorem Low.call (H : Low r α c l f a u) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hf : f ≠ l)
    (hS : Stay r α c e u) (C : Fix w.1.col (plc r α c u) (tgt r α c u) e l) : ∃ k, Call r α c l f a k u ∧ rr w.1.col a < k := by
  obtain ⟨Q, σ, β, s', hσ, hQ, hs, b0, b1, hz, -⟩ := (SevenOddHeld.look_turn hδ hr hn h2 hS H.look).2
  have hL : Look w.1.col (plc r α c u) a (tgt r α c (u + 1) a) := ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl H.off H.al H.calm hL with h | ⟨L, k, k1, k2, h1, h3, -, -, -, h4, -⟩
  · exact absurd h H.new
  obtain ⟨L', k', k1', k2', h1', h5, -⟩ := call_level C H.off H.al hf H.fa H.calm hL H.new H.near
  obtain ⟨-, rfl⟩ := C.dec H.al H.al k1 k2 k1' k2' h1 h1'
  have hLL : L = L' := by
    have h6 := congrArg Prod.snd (h1.symm.trans h1')
    unfold sig at h6; simp only at h6; linarith
  subst hLL
  have h7 := H.low
  rw [h5, row_eq] at h7
  unfold row at h4
  have h8 : (rr w.1.col a : ℝ) < k := by linarith
  have h8 : rr w.1.col a < k := by exact_mod_cast h8
  exact ⟨k, ⟨H.al, k1, k2, h8.ne', by rw [h5]; exact h1⟩, h8⟩

/-- **Seven robots, two colours, from any state in which the way of the leader is known.**  While a follower `f` that reads no last signal from below is at most `1/10` lower than at the start, and after three different followers got
targets below their right rows, the leader does not *Look* any more from the places of a service or of a homecoming, and no other follower than the third gets such a target. -/
theorem three_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hf : f ≠ l) (h0 : (tgt r α c s f).2 ≤ (plc r α c s f).2)
    (hw : Way w.1.col (plc r α c s) l f (tgt r α c s l)) (hW : ∀ v, s ≤ v → v < T → r.Looks v f → ¬ Raised w.1.col (plc r α c v) l f)
    (hB : (plc r α c s f).2 ≤ (plc r α c T f).2 + 1 / 10) {a₁ a₂ a₃ : Fin w.1.n} {u₁ u₂ u₃ : ℕ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (s1 : s ≤ u₁) (s2 : u₁ ≤ u₂) (s3 : u₂ ≤ u₃) (s4 : u₃ ≤ T) (H₁ : Low r α c l f a₁ u₁) (H₂ : Low r α c l f a₂ u₂) (H₃ : Low r α c l f a₃ u₃) :
    (∀ t, u₃ ≤ t → t ≤ T → r.Looks t l → ¬ Back w.1.col (plc r α c t) l) ∧ ∀ a t, u₃ ≤ t → t ≤ T → Low r α c l f a t → a = a₃ := by
  have hn : 5 ≤ w.1.n := by omega
  have two : ∀ {a u}, s ≤ u → Low r α c l f a u → Call r α c l f a 2 u := fun {a u} hu H => by
    obtain ⟨k, K, hk⟩ := H.call hδ hr hn h2 hf (C u hu).1 (C u hu).2
    have h1 : 1 ≤ rr w.1.col a := rk_pos (mem_palette _ a)
    have h3 := K.k2
    obtain rfl : k = 2 := by omega
    exact K
  have c1 := two s1 H₁
  have c2 := two (by omega) H₂
  have c3 := two (by omega) H₃
  constructor
  · intro t t1 t2 t3 t4
    have K : Calls r α c l f (plc r α c T f).2 s T 3 (fun i => if i = 0 then a₁ else if i = 1 then a₂ else a₃) (fun _ => 2) (fun i => if i = 0 then u₁ else if i = 1 then u₂ else u₃) := by
      refine ⟨hf, h0, hw, hW, fun i hi => ?_, fun i hi => ?_, le_rfl⟩
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact ⟨s1, show u₁ ≤ T by omega, c1⟩
        · exact ⟨show s ≤ u₂ by omega, show u₂ ≤ T by omega, c2⟩
        · exact ⟨show s ≤ u₃ by omega, s4, c3⟩
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact ⟨s2, fun h => h12 h.1⟩
        · exact ⟨s3, fun h => h23 h.1⟩
    have h3 := K.three h7 hκ le_rfl (fun _ _ => rfl) C h12 h13 h23
    have h4 := K.sum_back (M := 2) hδ hr hn h2 C ⟨t, t1, t2, t3, t4⟩
    linarith
  · intro a t t1 t2 H
    by_contra hne
    have c4 := two (by omega) H
    have K : Calls r α c l f (plc r α c T f).2 s T 4 (fun i => if i = 0 then a₁ else if i = 1 then a₂ else if i = 2 then a₃ else a) (fun _ => 2)
        (fun i => if i = 0 then u₁ else if i = 1 then u₂ else if i = 2 then u₃ else t) := by
      refine ⟨hf, h0, hw, hW, fun i hi => ?_, fun i hi => ?_, le_rfl⟩
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact ⟨s1, show u₁ ≤ T by omega, c1⟩
        · exact ⟨show s ≤ u₂ by omega, show u₂ ≤ T by omega, c2⟩
        · exact ⟨show s ≤ u₃ by omega, s4, c3⟩
        · exact ⟨show s ≤ t by omega, t2, c4⟩
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact ⟨s2, fun h => h12 h.1⟩
        · exact ⟨s3, fun h => h23 h.1⟩
        · exact ⟨t1, fun h => hne h.1.symm⟩
    have h3 := K.three h7 hκ (by omega) (fun _ _ => rfl) C h12 h13 h23
    have h4 := K.sum_le (M := 3) hδ hr hn h2 C
    linarith

/-! ## After an entry -/

open SevenOddEnter (Entry entry_shape)

/-- **At an entry**: every follower rests, and the way of the leader is not below any of them. -/
theorem entry_way (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) :
    tgt r α c s f = plc r α c s f ∧ Way w.1.col (plc r α c s) l f (tgt r α c s l) := by
  obtain ⟨h1, h3, h4, -⟩ := entry_shape ho hn hE.framed hE.row hl
  have e : ∀ q : P, (spot w.1.n α c 0 q).2 = (q 1 - 0) / α := fun q => rfl
  refine ⟨by unfold tgt plc shape; rw [(h3 f hf).1], .inr (.inl ⟨?_, ?_⟩)⟩
  · show (spot _ _ _ _ _).2 ≤ (spot _ _ _ _ _).2
    rw [e, e, h1 f l]
  · show (spot _ _ _ _ _).2 ≤ (spot _ _ _ _ _).2
    rw [e, e, h4, h1 f l]

/-- The state of an entry stays. -/
theorem entry_fix (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s)
    (hl : Leads (plc r α c s) 0 l) : ∃ e, ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l := by
  obtain ⟨hα, e, he⟩ := id hE.framed
  have hS : ∀ t ≥ s, Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  exact ⟨e, fun t ht => ⟨hS t ht, ho, hn, h2, w.2.2.2, fun j => ((hS t ht).2 j).1, fun j => ((hS t ht).2 j).2,
    SevenReturns.lead_same hn (hS s le_rfl) (hS t ht) hl⟩⟩

/-- **After an entry, every wrong signal under the height of a follower that has not risen is given on a way outwards that does not go up**: any odd `n ≥ 5`, any number of colours. -/
theorem entry_out (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s)
    (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (su : s ≤ u) (hW : ∀ v, s ≤ v → v < u → r.Looks v f → ¬ Raised w.1.col (plc r α c v) l f)
    (H : Call r α c l f a k u) :
    Out (plc r α c u l) (tgt r α c u l) (fun _ : Fin w.1.n => False) (plc r α c u) ∧ (tgt r α c u l).2 ≤ (plc r α c u l).2 := by
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  obtain ⟨h1, h3⟩ := entry_way ho hn hE hl hf
  exact (way_run hδ hr hn h2 C hf (by rw [h1]) h3 su hW).wrong (C u su).2 H.al H.k1 H.k2 H.wrong H.at_sig

/-- **Seven robots, two colours, after an entry**: `three_low` with no hypothesis on the leader. -/
theorem entry_three (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (hW : ∀ v, s ≤ v → v < T → r.Looks v f → ¬ Raised w.1.col (plc r α c v) l f)
    (hB : (plc r α c s f).2 ≤ (plc r α c T f).2 + 1 / 10) {a₁ a₂ a₃ : Fin w.1.n} {u₁ u₂ u₃ : ℕ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (s1 : s ≤ u₁) (s2 : u₁ ≤ u₂) (s3 : u₂ ≤ u₃) (s4 : u₃ ≤ T) (H₁ : Low r α c l f a₁ u₁) (H₂ : Low r α c l f a₂ u₂) (H₃ : Low r α c l f a₃ u₃) :
    (∀ t, u₃ ≤ t → t ≤ T → r.Looks t l → ¬ Back w.1.col (plc r α c t) l) ∧ ∀ a t, u₃ ≤ t → t ≤ T → Low r α c l f a t → a = a₃ := by
  have ho : Odd w.1.n := by rw [h7]; decide
  obtain ⟨e, C⟩ := entry_fix hr ho (by omega) h2 hE hl
  obtain ⟨h1, h3⟩ := entry_way ho (by omega) hE hl hf
  exact three_low hδ hr h7 h2 hκ C hf (by rw [h1]) h3 hW hB h12 h13 h23 s1 s2 s3 s4 H₁ H₂ H₃

/-- **Seven robots, two colours, after an entry: at most three followers get targets that are too low** as long as a follower `f`, which reads no last signal from below, is at most `1/10` lower than at the entry; so **two further
followers beside `f` get no such target**. -/
theorem entry_few (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (hW : ∀ v, s ≤ v → v < T → r.Looks v f → ¬ Raised w.1.col (plc r α c v) l f)
    (hB : (plc r α c s f).2 ≤ (plc r α c T f).2 + 1 / 10) :
    (Finset.univ.filter fun a => ∃ t, s ≤ t ∧ t ≤ T ∧ Low r α c l f a t).card ≤ 3 ∧
      ∃ g h, g ≠ h ∧ g ≠ l ∧ h ≠ l ∧ g ≠ f ∧ h ≠ f ∧ ∀ t, s ≤ t → t ≤ T → ¬ Low r α c l f g t ∧ ¬ Low r α c l f h t := by
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.filter fun a => ∃ t, s ≤ t ∧ t ≤ T ∧ Low r α c l f a t := ⟨_, rfl⟩
  have mem : ∀ a, a ∈ S ↔ ∃ t, s ≤ t ∧ t ≤ T ∧ Low r α c l f a t := fun a => by rw [hS]; simp
  rw [← hS]
  have h3 : S.card ≤ 3 := by
    by_contra hc
    push Not at hc
    choose! τ hτ using fun a (ha : a ∈ S) => (mem a).1 ha
    obtain ⟨a₄, m4, x4⟩ := S.exists_max_image τ (Finset.card_pos.1 (by omega))
    have c4 := Finset.card_erase_of_mem m4
    obtain ⟨a₃, m3, x3⟩ := (S.erase a₄).exists_max_image τ (Finset.card_pos.1 (by omega))
    have c3 := Finset.card_erase_of_mem m3
    obtain ⟨a₂, m2, x2⟩ := ((S.erase a₄).erase a₃).exists_max_image τ (Finset.card_pos.1 (by omega))
    have c2 := Finset.card_erase_of_mem m2
    obtain ⟨a₁, m1⟩ := Finset.card_pos.1 (by omega : 0 < (((S.erase a₄).erase a₃).erase a₂).card)
    have n1 := Finset.mem_erase.1 m1
    have n1' := Finset.mem_erase.1 n1.2
    have n2 := Finset.mem_erase.1 m2
    have n3 := Finset.mem_erase.1 m3
    have g3 := hτ a₃ n3.2
    have g4 := hτ a₄ m4
    exact n3.1 ((entry_three hδ hr h7 h2 hκ hE hl hf hW hB n1.1 n1'.1 n2.1 (hτ a₁ (Finset.mem_erase.1 n1'.2).2).1 (x2 a₁ n1.2) (x3 a₂ n2.2) g3.2.1
      (hτ a₁ (Finset.mem_erase.1 n1'.2).2).2.2 (hτ a₂ (Finset.mem_erase.1 n2.2).2).2.2 g3.2.2).2 a₄ (τ a₄) (x4 a₃ n3.2) g4.2.1 g4.2.2).symm
  refine ⟨h3, ?_⟩
  have c1 : (insert l (insert f S)).card ≤ 5 := (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le f S; omega)
  have c2 := Finset.card_compl (insert l (insert f S))
  rw [Fintype.card_fin] at c2
  obtain ⟨g, hg, h, hh, hgh⟩ := Finset.one_lt_card.1 (by omega : 1 < (insert l (insert f S))ᶜ.card)
  simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hg hh
  exact ⟨g, h, hgh, hg.1, hh.1, hg.2.1, hh.2.1, fun t t1 t2 => ⟨fun H => hg.2.2 ((mem g).2 ⟨t, t1, t2, H⟩), fun H => hh.2.2 ((mem h).2 ⟨t, t1, t2, H⟩)⟩⟩

end runs

end SevenOddPrice

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
