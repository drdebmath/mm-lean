module

public import Mathlib.Analysis.Real.Pi.Bounds
public import MobilityMatters.Survey.Separation.Async.SevenOddLeft

/-!
# Seventh revision, odd teams, two colours: what a wrong call costs, and how many low followers a waiting follower allows

`SevenOddLeft.left_iff` leaves for two colours the statement `LooseTwo`: runs after an entry with two or more pending followers that never reach a state `Closed`.  A follower is *low* here if a signal for another rank gave it a
target below its row (a *wrong call*).  This file gives a bound on the number of low followers.  **`LooseTwo` itself stays open**, and so do both steps that the task asked for (see "Open").

**Results.**

* `lower`, `lower_home`, `outwards`: after a wrong call the leader is on a signal point of the disc.  Until its next *Look* from the places of a service or of a homecoming it only goes outwards and not up.  So it meets the next
  service on a strictly flatter ray, and the level `Ξ` of this service is lower than the level of the call by at least `cost`: a third of the difference of the sines of two neighbouring angles of signals.
* `Paid.pays`, `Chain.sum_le`: a follower `f` that waits on the level is lower by `cost` after each such call.  So **the costs of all these calls together are at most the height that `f` has above its last place**; any odd
  `n ≥ 5`, any number of colours, any number of calls.  Rule W leaves `1/10` for this.
* `Chain.not_three`: for **seven robots and two colours three different columns cost more than `1/10`** (`three_cost`; the true value is about `.1021`).  So at most two followers are called wrongly at this price while a
  third one waits.
* `two_iff`: this bound can be used as a further hypothesis in `LooseTwo`.  `LoosePaid` is `LooseTwo` with the bound of `Chain.not_three` added; it is not a list of the states that are missing.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the
paper.  The cost and the bound are ours and are not in the paper.

## Which followers fix the level

Two followers that rest, each on the level or on its row, and that no signal can call, fix the level.  Such are the followers of the first rank that are not low, and those of the last rank that are not the nearest ones.  If all
followers of the first rank are low, nobody fixes it.  Then a bound from a planted state is **not possible for `n ≥ 7` either**: the round of `SevenOddLast.endless` (five robots) also goes through for `n = 7` and `n = 9`, with one
equally far pair of the leader's colour and all followers of the first rank low.  This was checked by a program step by step for 40 rounds, not in Lean.  So a proof must use the entry, and here it is used by the `1/10` of rule W.
In the run `SevenOddEntry.two_wrong_calls` two followers are low, which agrees with `Chain.not_three` (compared by hand).

The program also gives the least cost of calling all followers of the first rank but one, **if exactly one equally far pair of followers has the leader's colour**: `.0473` for `n = 5`, `.1021` for `n = 7`, `.1443` for `n = 9`, and more
for larger `n`.  That it grows with `n` was checked by program for odd `n` from `7` to `39` only.  (`three_cost` is about any three different columns and does not need the pair.)  So **for `n = 5` this bound alone does
not keep two followers that fix the level**; five robots need another argument.

## Status

`Run` is: `0 < δ`, admitted run, `n ≥ 5`, two colours or more, and from the first time on the cells stay (`Stay`) and `Fix` holds.  `Fix` is: odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads.

| statement | status | hypotheses |
|---|---|---|
| `sig_form`, `cost_pos` | PROVED | odd `n`, a column of a follower, a rank of the palette |
| `lower`, `lower_home` | PROVED | `Fix` (for `lower` at both times); the leader first on the signal point of `a` under `L` (for `lower`: for a rank not that of `a`), then `Rel`, then at the places of a service or homecoming |
| `look_out` | PROVED | `Fix`, one *Look* of the leader off the middle column, neither from a homecoming nor from a service |
| `foll_le` | PROVED | odd `n ≥ 5`, a frame, `l` leads, not `Lifts` |
| `call_level` | PROVED | `Fix`, the leader off the middle column and at most `1` above `f`, not rule W, a new target of `a` |
| `outwards` | PROVED | `Run`; at the start the leader is off the middle column with its target outwards and not above it; no *Look* of it from a service or homecoming before `t` |
| `Paid.pays` | PROVED | `Run`, `Paid` |
| `waits_le` | PROVED | `Run`; the first target of `f` is not above it; `f` does not *Look* in a state `Lifts` |
| `Chain.sum_le` | PROVED | `Run`, `Chain` |
| `numbers`, `cost_seven`, `three_cost` | PROVED | `n = 7`, two colours, signals for the second rank |
| `Chain.not_three` | PROVED | `Run`, `n = 7`, exactly two colours, `Chain` of three calls for the second rank, `f` at most `1/10` above `B` at the start |
| `two_iff` | PROVED | none |
| `LoosePaid` | STATED ONLY; equivalent to `LooseTwo` | |
| `SevenOddLeft.LooseTwo` | OPEN | |

**Hypotheses inside `Paid` and `Chain` that are not derived from the run here.**  `Paid.out`, `Paid.down`: the leader is on its way outwards at the call (by hand: on a ray or a way home of a level not below the present one, a wrong signal
point would need a higher level).  `Paid.back`: the leader comes back to a service or homecoming.  `Paid.waits`: `f` is on the level (`call_level` gives it if the leader is at most `1` above `f`).  `Chain.calm`: `f` does not *Look* in a state `Lifts`.

## Open

1. From at least two followers that fix the level to the end of the run, with several low followers: the final phase with several old low targets is not covered.
2. A bound on the epochs until the leader is at a place of a service, or the state is `Closed`: not treated.  The hard states are homecomings and last signals on the middle column.
3. Wrong calls after which the leader never comes back to a service.  They have no price here, and `Chain` does not count them.
4. `n = 5`: see above.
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

namespace SevenOddTwo

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv foll_iff same_col sig_facts sig_dec offs_mid own_mid mix_abs)
open SevenSpanMid (rr row_eq rr_one Gd Mv)
open SevenMixed (Turn Snd)
open SevenOddHeld (Fix Brk lead_see event)
open SevenReturns (Stay)

/-! ## The price of a return -/

section grid

variable {n m κ k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l a f g : Fin n} {p z : ℝ × ℝ} {L Ξ V ρ u : ℝ}

/-- **The price of a return** after a signal for the column `u` and the rank `k`: a third of the difference of the sines of the angle of this signal and of the next flatter angle. -/
def cost (n κ : ℕ) (u : ℝ) (k : ℕ) : ℝ := (Real.sin (ang n κ 0 u k) - Real.sin (ang n κ 0 u k - Real.pi / (n * κ))) / 3

/-- A signal point, with its angle as a multiple of `π / (n κ)`. -/
theorem sig_form (ho : Odd n) (hu : OnCol n u) (hf : Foll n u) (k1 : 1 ≤ k) (k2 : k ≤ κ) : ∃ (N : ℕ) (s : ℝ), 1 ≤ N ∧ (s = 1 ∨ s = -1) ∧
    ang n κ 0 u k = N * (Real.pi / (n * κ)) ∧ N * (Real.pi / (n * κ)) < Real.pi / 2 ∧
    ∀ Ξ, sig n κ 0 Ξ u k = (s * (Real.cos (N * (Real.pi / (n * κ))) / 3), Ξ - Real.sin (N * (Real.pi / (n * κ))) / 3) := by
  obtain ⟨i, s, hi, hin, hs, e1⟩ := col_offset ((base_odd ho).2 rfl) hu (own_mid u) hf
  rw [zero_add] at e1
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have κ1 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ea : |u - 0| = i := by rw [sub_zero, e1]; rcases hs with rfl | rfl <;> simp
  have es : Real.sign (u - 0) = s := by
    rw [sub_zero, e1]
    rcases hs with rfl | rfl
    · exact Real.sign_of_pos (by linarith)
    · exact Real.sign_of_neg (by linarith)
  have hN : ang n κ 0 u k = (((i - 1) * κ + k : ℕ) : ℝ) * (Real.pi / (n * κ)) := by
    unfold ang; rw [ea]; push_cast [Nat.cast_sub hi]; ring
  refine ⟨(i - 1) * κ + k, s, by omega, hs, hN, ?_, fun Ξ => ?_⟩
  · have h1 : (((i - 1) * κ + k : ℕ) : ℝ) ≤ i * κ := by
      have : (i - 1) * κ + k ≤ i * κ := by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]; omega
      exact_mod_cast this
    have h2 : 2 * (i : ℝ) < n := by exact_mod_cast hin
    rw [← mul_div_assoc, div_lt_div_iff₀ (mul_pos n1 κ1) two_pos]
    have h3 : (((i - 1) * κ + k : ℕ) : ℝ) * 2 < n * κ := by nlinarith
    nlinarith [Real.pi_pos]
  · unfold sig; rw [es, hN, zero_add]

theorem cost_pos (ho : Odd n) (hu : OnCol n u) (hf : Foll n u) (k1 : 1 ≤ k) (k2 : k ≤ κ) : 0 < cost n κ u k := by
  obtain ⟨N, s, N1, -, hN, hlt, -⟩ := sig_form ho hu hf k1 k2
  have n1 : (0 : ℝ) < n := by
    obtain ⟨j, rfl⟩ := ho; positivity
  have κ1 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hU : 0 < Real.pi / (n * κ) := by positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  unfold cost
  rw [hN]
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := N * (Real.pi / (n * κ)) - Real.pi / (n * κ)) (by nlinarith [Real.pi_pos]) hlt.le (by linarith)
  linarith

/-- The leader has been at `p` and is now at `z`: on the same side, not higher, and not further in as long as it is less than `2/5` out. -/
def Rel (p z : ℝ × ℝ) : Prop := 0 < p.1 * z.1 ∧ z.2 ≤ p.2 ∧ (|z.1| < 2 / 5 → |p.1| ≤ |z.1|)

/-- **The next service after a wrong call is lower.**  The leader was on the signal point of `a` for the rank `k`, not the rank of `a`, under the level `L`; then it only went outwards and not up.
If it is now at a place of a service under `Ξ`, then `Ξ` is lower than `L` by `cost` at least. -/
theorem lower (C : Fix col x y e l) (C' : Fix col x' y' e l) (al : a ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hk : k ≠ rr col a)
    (hp : p = sig n (palette col).card 0 L (x a).1 k) (hR : Rel p (x' l)) (hS : Srv col x' l Ξ) : Ξ + cost n (palette col).card (x a).1 k ≤ L := by
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := hS
  obtain ⟨N, s, N1, hs, hN, hlt, hsig⟩ := sig_form C.ho (C.onc al) (C.fol al) k1 k2
  obtain ⟨M, s', M1, hs', -, hlt', hsig'⟩ := sig_form C'.ho (C'.onc hq) (C'.fol hq) (rk_pos (mem_palette col q)) (rk_le (palette col) (col q))
  have r3 := (C'.ray hq t0 t1 ht).2.2.2
  obtain ⟨h1, h2, h3⟩ := hR
  have h3 := h3 (by linarith)
  have hsq : signalFor col x' 0 Ξ q = _ := hsig' Ξ
  rw [hsig L] at hp
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  unfold cost
  rw [hN]
  obtain ⟨U, hU⟩ : ∃ U, U = Real.pi / (n * (palette col).card) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  rw [← hU] at hlt hlt' hp hsq ⊢
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have M1' : (1 : ℝ) ≤ M := by exact_mod_cast M1
  have cA : 0 < Real.cos (N * U) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hlt⟩
  have cB : 0 < Real.cos (M * U) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hlt'⟩
  have sB : 0 < Real.sin (M * U) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by linarith [Real.pi_pos])
  have as : ∀ {s : ℝ}, s = 1 ∨ s = -1 → |s| = 1 := fun h => by rcases h with rfl | rfl <;> simp
  have e1 : (x' l).1 = t * (s' * (Real.cos (M * U) / 3)) := by rw [ht, hsq]; unfold onWay; simp only; ring
  have e2 : (x' l).2 = Ξ - t * (Real.sin (M * U) / 3) := by rw [ht, hsq]; unfold onWay; simp only; ring
  have hle : Real.cos (N * U) ≤ t * Real.cos (M * U) := by
    rw [hp, e1] at h3
    simp only at h3
    rw [abs_mul, as hs, abs_mul, abs_mul, as hs', abs_of_nonneg t0, abs_of_pos (by linarith), abs_of_pos (by linarith)] at h3
    linarith
  have hle' : Real.cos (N * U) ≤ Real.cos (M * U) := by nlinarith
  have hMN : M ≤ N := by
    by_contra h
    push Not at h
    have : (N : ℝ) < M := by exact_mod_cast h
    exact absurd hle' (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by nlinarith)))
  have hne : M ≠ N := fun h => by
    subst h
    have hss : s = s' := by
      rw [hp, e1] at h1
      simp only at h1
      have tp : 0 < t := by
        rcases t0.eq_or_lt with h | h
        · rw [← h] at hle; linarith
        · exact h
      have h5 : 0 < Real.cos (M * U) / 3 * (t * (Real.cos (M * U) / 3)) := by positivity
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; nlinarith)
    have h4 : sig n (palette col).card 0 0 (x a).1 k = sig n (palette col).card 0 0 (x' q).1 (rr col q) := by rw [hsig 0, hsig' 0, hss]
    obtain ⟨h5, h6⟩ := sig_dec C.ho (C.onc al) (C.fol al) (C'.onc hq) (C'.fol hq) k1 k2 (rk_pos (mem_palette col q)) (rk_le _ _) h4
    have h7 : a = q := by
      rw [SevenSpanOdd.col_at C.hc (C.inn al), SevenSpanOdd.col_at C'.hc (C'.inn hq)] at h5
      have : ((e a : ℕ) : ℝ) = (e q : ℕ) := by linarith
      exact e.injective (Fin.ext (by exact_mod_cast this))
    exact hk (by rw [h6, h7])
  have h8 : (M : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : M + 1 ≤ N)
  have h9 : Real.sin (M * U) ≤ Real.sin (N * U - U) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) (by linarith) (by nlinarith)
  rw [hp, e2] at h2
  simp only at h2
  nlinarith

/-- The view of a homecoming: all followers on one height `V`, the leader above it on its home line. -/
def Hom (x : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) : Prop := (∀ j, j ≠ l → (x j).2 = V) ∧ |(x l).1| ≤ 2 / 5 ∧ (x l).2 = V + |(x l).1| / 4

/-- The same for a homecoming. -/
theorem lower_home (C : Fix col x y e l) (al : a ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hp : p = sig n (palette col).card 0 L (x a).1 k) (hR : Rel p (x' l)) (hH : Hom x' l V) : V + cost n (palette col).card (x a).1 k ≤ L := by
  obtain ⟨N, s, N1, -, hN, hlt, hsig⟩ := sig_form C.ho (C.onc al) (C.fol al) k1 k2
  have h2 := hR.2.1
  rw [hsig L] at hp
  rw [hp, hH.2.2] at h2
  simp only at h2
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  unfold cost
  rw [hN]
  obtain ⟨U, hU⟩ : ∃ U, U = Real.pi / (n * (palette col).card) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  rw [← hU] at hlt h2 ⊢
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := N * U - U) (by nlinarith) (by linarith [Real.pi_pos])
  linarith [abs_nonneg (x' l).1]

/-- **One *Look* of the leader off the middle column that is neither a homecoming nor at a place of a service**: the new target is outwards or down, and not higher. -/
theorem look_out (C : Fix col x y e l) (h0 : (x l).1 ≠ 0) (hH : ∀ V, ¬ Hom x l V) (hS : ∀ Ξ, ¬ Srv col x l Ξ) (hT : Turn col x l ρ z) :
    Out (x l) z (fun _ : Fin n => False) x ∧ z.2 ≤ (x l).2 := by
  by_cases hW : ∃ h, WaitAt n (Finset.univ.image x) h
  · suffices h : z = x l by rw [h]; exact ⟨Out.self h0, le_rfl⟩
    obtain ⟨Q, σ, β, t, -, hQ, hs, -, -, rfl, -⟩ := hT
    have hA := SevenSpan.pts_iff hQ
    rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, -, ⟨hu, -⟩ | ⟨-, ht⟩⟩ | ⟨hno, -⟩⟩
    · obtain ⟨h1, h3, -⟩ := (SevenSpan.home_iff hA).1 hH'
      have := h3 0 l C.hl
      rw [offs_mid] at this
      exact absurd ⟨fun j hj => by linarith [h1 j (C.inn hj)], this.1.2, by linarith [this.2]⟩ (hH (H + (x l).2))
    · exact absurd C.hl (SevenSpan.not_lead hu)
    · rw [ht]; exact SevenSpan.way_self (x l) β
    · obtain ⟨h, hW⟩ := hW
      obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW
      exact absurd ⟨h - (x l).2, (SevenSpan.wait_iff hA).2 ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hno
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | h | ⟨h, -⟩
  · exact absurd ⟨h1, h2, h3⟩ (hH V)
  · exact ⟨(h.out h0).mono fun _ h => h.elim, h.le⟩
  · obtain ⟨-, Ξ, h⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
    exact absurd h (hS Ξ)

end grid

/-! ## The follower that waits -/

section wait

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l i : Fin n} {z : ℝ × ℝ}

/-- The follower `i` can get a target above its place: the state is that of rule W, or the leader is on the middle column and `i` is less than `1/4` below the row that it reads from a last signal. -/
def Lifts (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) : Prop :=
  (∃ h, WaitAt n (Finset.univ.image x) h) ∨ ((x l).1 = 0 ∧ ∃ z M k, SevenSpanMid.LastSig col x l i z M k ∧ (x i).2 ≠ M - k)

/-- **In every other state a follower gets no target above its place.** -/
theorem foll_le (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (hi : i ≠ l)
    (hW : ¬ Lifts col x l i) (hL : Look col x i z) : z.2 ≤ (x i).2 := by
  have hW' : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := fun h => hW (.inl h)
  by_cases h0 : (x l).1 = 0
  · rcases SevenSpanMid.last_look ho hn hc hl h0 hi hW' hL with h | ⟨M, k, h⟩
    · rw [h]
    · have h3 : (x i).2 = M - k := by by_contra h3; exact hW (.inr ⟨h0, z, M, k, h, h3⟩)
      rw [h3]; exact h.new.2
  · rcases SevenSpanMid.call_look ho hn hc hl h0 hi hW' hL with h | ⟨Ξ, k, -, -, -, -, -, -, -, -, h⟩
    · rw [h]
    · exact h

/-- **What a call says while the follower `f` waits.**  If the *Look* of `a` gives a new target and `f` is at most `1` below the leader, then the leader is on a signal point of `a` under the height of `f`;
if the new target is below the row of `a`, the rank of the signal is not that of `a`. -/
theorem call_level {y : Fin n → ℝ × ℝ} {a f : Fin n} (C : Fix col x y e l) (h0 : (x l).1 ≠ 0) (al : a ≠ l) (fl : f ≠ l) (fa : f ≠ a)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hL : Look col x a z) (hz : z ≠ x a) (hf : (x l).2 ≤ (x f).2 + 1) :
    ∃ L k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 L (x a).1 k ∧ (x f).2 = L ∧ (z.2 < rowOf col L a → k ≠ rr col a) := by
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 al hW hL with h | ⟨L, k, k1, k2, h1, h3, -, -, -, h4, -⟩
  · exact absurd h hz
  refine ⟨L, k, k1, k2, h1, ?_, fun h hk => ?_⟩
  · rcases h3 f fl fa with h | h
    · exact h
    · exfalso
      obtain ⟨N, s, -, -, -, -, hs⟩ := sig_form C.ho (C.onc al) (C.fol al) k1 k2
      have h5 : (x l).2 = L - Real.sin (N * (Real.pi / (n * (palette col).card))) / 3 := by rw [h1, hs]
      have h6 := Real.sin_le_one (N * (Real.pi / (n * (palette col).card)))
      have h7 := rr_one col f
      rw [row_eq] at h
      linarith
  · rw [row_eq] at h
    rw [hk] at h4
    unfold row at h4
    linarith

end wait

/-! ## In a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l a f : Fin w.1.n} {s t u k : ℕ} {L B : ℝ}

/-- The places of a service or of a homecoming. -/
def Back (col : Fin w.1.n → Fin w.1.m) (x : Fin w.1.n → ℝ × ℝ) (l : Fin w.1.n) : Prop := (∃ Ξ, Srv col x l Ξ) ∨ ∃ V, Hom x l V

/-- **A paid call.**  At the time `u` the leader is on the signal point of `a` for the rank `k` under the level `L`, `k` is not the rank of `a`, and the leader is not on its way inwards or up; the follower `f` is on the level.
The time `t` is the first one at which the leader *Looks* from the places of a service or of a homecoming, or an earlier one at which it is at such places. -/
structure Paid (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l f a : Fin w.1.n) (k : ℕ) (L : ℝ) (u t : ℕ) : Prop where
  al : a ≠ l
  k1 : 1 ≤ k
  k2 : k ≤ (palette w.1.col).card
  wrong : k ≠ rr w.1.col a
  at_sig : plc r α c u l = sig w.1.n (palette w.1.col).card 0 L (plc r α c u a).1 k
  out : Out (plc r α c u l) (tgt r α c u l) (fun _ : Fin w.1.n => False) (plc r α c u)
  down : (tgt r α c u l).2 ≤ (plc r α c u l).2
  waits : (plc r α c u f).2 = L
  le : u ≤ t
  first : ∀ v, u ≤ v → v < t → r.Looks v l → ¬ Back w.1.col (plc r α c v) l
  back : Back w.1.col (plc r α c t) l

/-- **Until the next service or homecoming the leader only goes outwards, and not up.** -/
theorem outwards (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ u, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l)
    (h0 : Out (plc r α c u l) (tgt r α c u l) (fun _ : Fin w.1.n => False) (plc r α c u)) (hd : (tgt r α c u l).2 ≤ (plc r α c u l).2) (ut : u ≤ t) :
    (∀ v, u ≤ v → v < t → r.Looks v l → ¬ Back w.1.col (plc r α c v) l) →
    Rel (plc r α c u l) (plc r α c t l) ∧ Out (plc r α c t l) (tgt r α c t l) (fun _ : Fin w.1.n => False) (plc r α c t) ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
  have ne : ∀ {b c : ℝ × ℝ} {x : Fin w.1.n → ℝ × ℝ}, Out b c (fun _ : Fin w.1.n => False) x → b.1 ≠ 0 := fun h h' => by
    have := h.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  induction t, ut using Nat.le_induction with
  | base => exact fun _ => ⟨⟨by have := sq_pos_of_ne_zero (ne h0); nlinarith, le_rfl, fun _ => le_rfl⟩, h0, hd⟩
  | succ t ut ih =>
    intro hno
    obtain ⟨⟨g1, g2, g3⟩, hO, hy⟩ := ih fun v v1 v2 => hno v v1 (by omega)
    obtain ⟨hS, F⟩ := C t ut
    rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, -, h3, h4, hT⟩
    · obtain ⟨β, b0, b1, hx⟩ := hm l
      have e2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [hx]; rfl
      have w1 := hO.way b0 b1
      have m1 := hO.move b0 b1
      rw [← hx] at w1 m1
      rw [e1]
      have q1 := m1.side
      have q2 := hO.side
      refine ⟨⟨?_, by nlinarith, fun h => (g3 (w1.1 h).1).trans (w1.1 h).2.1⟩, m1.mono fun _ h => h.elim, by nlinarith⟩
      rcases mul_pos_iff.1 q2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact mul_pos ((pos_iff_pos_of_mul_pos g1).2 a1) ((pos_iff_pos_of_mul_pos q1).2 a2)
      · exact mul_pos_of_neg_of_neg ((neg_iff_neg_of_mul_pos g1).2 a1) ((neg_iff_neg_of_mul_pos q1).2 a2)
    · rw [h3]
      refine ⟨⟨g1, g2, g3⟩, ?_⟩
      by_cases h : tgt r α c (t + 1) l = tgt r α c t l
      · rw [h]; exact ⟨hO, hy⟩
      have hi : i = l := by by_contra hi; exact h (h4 l fun h => hi h.symm)
      subst hi
      have hb := hno t ut (by omega) (SevenMixed.looks_of_change hr fun h' => h (by unfold tgt shape; rw [h']))
      exact look_out F (ne hO) (fun V hV => hb (.inr ⟨V, hV⟩)) (fun Ξ hΞ => hb (.inl ⟨Ξ, hΞ⟩)) hT

/-- **What a paid call costs**: at its end the waiting follower is lower by `cost` than at the call. -/
theorem Paid.pays (P : Paid r α c l f a k L u t) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ u, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hf : f ≠ l) :
    (plc r α c t f).2 + cost w.1.n (palette w.1.col).card (plc r α c u a).1 k ≤ L := by
  have hR := (outwards hδ hr hn h2 C P.out P.down P.le P.first).1
  rcases P.back with ⟨Ξ, hS⟩ | ⟨V, hV⟩
  · have h1 := lower (C u le_rfl).2 (C t P.le).2 P.al P.k1 P.k2 P.wrong P.at_sig hR hS
    obtain ⟨q, -, -, -, h3⟩ := hS
    have h4 : (plc r α c t f).2 ≤ Ξ := by
      rcases h3 f hf with h | h | h
      · exact h.le
      · rw [h, row_eq]; have := rr_one w.1.col f; linarith
      · exact h.2.1.le
    linarith
  · have h1 := lower_home (C u le_rfl).2 P.al P.k1 P.k2 P.at_sig hR hV
    rw [hV.1 f hf]; exact h1

/-- **A waiting follower does not rise** as long as it does not *Look* in a state `Lifts`. -/
theorem waits_le (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hf : f ≠ l) (h0 : (tgt r α c s f).2 ≤ (plc r α c s f).2) (st : s ≤ t) :
    (∀ v, s ≤ v → v < t → r.Looks v f → ¬ Lifts w.1.col (plc r α c v) l f) →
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
        exact foll_le F.ho F.hn F.hc F.hl hf (hW t st (by omega) (SevenMixed.looks_of_change hr fun h' => h (by unfold tgt shape; rw [h']))) ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩
    refine ⟨?_, key.2⟩
    rcases u2.eq_or_lt with h | h
    · rw [h]
    · exact key.1.trans (ih u u1 (by omega)).1

/-- **`M` paid calls, one after the other, while the follower `f` waits** between the times `s` and `T`: it does not *Look* in a state `Lifts`, and it is not lower than `B` at the end. -/
structure Chain (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l f : Fin w.1.n) (B : ℝ) (s T M : ℕ) (a : ℕ → Fin w.1.n) (k : ℕ → ℕ) (L : ℕ → ℝ) (u t : ℕ → ℕ) : Prop where
  foll : f ≠ l
  start : (tgt r α c s f).2 ≤ (plc r α c s f).2
  calm : ∀ v, s ≤ v → v < T → r.Looks v f → ¬ Lifts w.1.col (plc r α c v) l f
  paid : ∀ i < M, s ≤ u i ∧ t i ≤ T ∧ Paid r α c l f (a i) (k i) (L i) (u i) (t i)
  next : ∀ i, i + 1 < M → t i ≤ u (i + 1)
  low : B ≤ (plc r α c T f).2

variable {T M : ℕ} {a' : ℕ → Fin w.1.n} {k' : ℕ → ℕ} {L' : ℕ → ℝ} {u' t' : ℕ → ℕ}

/-- **The budget**: the costs of all paid calls together are at most the height that the waiting follower has at the start, above `B`.  Any number of robots, colours and calls. -/
theorem Chain.sum_le (H : Chain r α c l f B s T M a' k' L' u' t') (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (sT : s ≤ T) :
    ∑ i ∈ Finset.range M, cost w.1.n (palette w.1.col).card (plc r α c (u' i) (a' i)).1 (k' i) ≤ (plc r α c s f).2 - B := by
  have mono : ∀ {p q}, s ≤ p → p ≤ q → q ≤ T → (plc r α c q f).2 ≤ (plc r α c p f).2 := fun {p q} h1 h3 h4 =>
    (waits_le hδ hr hn h2 C H.foll H.start (h1.trans h3) (fun v v1 v2 => H.calm v v1 (by omega)) p h1 h3).1
  have key : ∀ N, N ≤ M → ∀ q, s ≤ q → q ≤ T → (∀ i, i + 1 = N → t' i ≤ q) →
      ∑ i ∈ Finset.range N, cost w.1.n (palette w.1.col).card (plc r α c (u' i) (a' i)).1 (k' i) ≤ (plc r α c s f).2 - (plc r α c q f).2 := by
    intro N
    induction N with
    | zero => intro _ q q1 q2 _; have := mono le_rfl q1 q2; simp only [Finset.range_zero, Finset.sum_empty]; linarith
    | succ N ih =>
      intro hN q q1 q2 hq
      obtain ⟨p1, p2, P⟩ := H.paid N (by omega)
      have h3 := ih (by omega) (u' N) p1 (P.le.trans p2) fun i hi => by subst hi; exact H.next i (by omega)
      have h4 := P.pays hδ hr hn h2 (fun t ht => C t (p1.trans ht)) H.foll
      have h5 := mono (p1.trans P.le) (hq N rfl) q2
      rw [Finset.sum_range_succ]
      rw [P.waits] at h3
      linarith
  have := key M le_rfl T sT le_rfl fun i hi => (H.paid i (by omega)).2.1
  linarith [H.low]

end runs

/-! ## Seven robots -/

section seven

open Real in
/-- The numbers for the angle `π / 14`. -/
theorem numbers : 0.07386 ≤ cos (π / 14) - cos (2 * (π / 14)) ∧ 0.1581 ≤ cos (3 * (π / 14)) - cos (4 * (π / 14)) ∧ 0.1581 ≤ sin (2 * (π / 14)) - sin (π / 14) := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = π / 14 := ⟨_, rfl⟩
  rw [← hτ]
  have t1 : 0.22439 ≤ τ := by rw [hτ]; linarith
  have t2 : τ ≤ 0.225 := by rw [hτ]; linarith
  have b1 := (abs_le.1 (cos_bound (x := τ) (by rw [abs_of_pos (by linarith)]; linarith))).2
  rw [abs_of_pos (by linarith)] at b1
  have b2 := one_sub_sq_div_two_le_cos (x := τ)
  have b3 := sin_gt_sub_cube (x := τ) (by linarith)
  have q2 : τ ^ 2 ≤ 0.225 ^ 2 := pow_le_pow_left₀ (by linarith) t2 2
  have q2' : 0.22439 ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by norm_num) t1 2
  have q3 : τ ^ 3 ≤ 0.225 ^ 3 := pow_le_pow_left₀ (by linarith) t2 3
  have q4 : τ ^ 4 ≤ 0.225 ^ 4 := pow_le_pow_left₀ (by linarith) t2 4
  have e2 := cos_two_mul τ
  have e3 := cos_three_mul τ
  have e4 : cos (4 * τ) = 2 * cos (2 * τ) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  have s2 := sin_two_mul τ
  have s0 : 0.2214 ≤ sin τ := by norm_num at *; linarith
  obtain ⟨d, hd⟩ : ∃ d, cos τ = 0.97496 - d := ⟨0.97496 - cos τ, by ring⟩
  have d0 : 0 ≤ d := by norm_num at *; linarith
  have d1 : d ≤ 0.0004 := by norm_num at *; linarith
  have m1 := mul_nonneg d0 (sub_nonneg.2 d1)
  have m2 := mul_nonneg (mul_nonneg d0 d0) (sub_nonneg.2 d1)
  have m3 := mul_nonneg (mul_nonneg d0 (mul_nonneg d0 d0)) (sub_nonneg.2 d1)
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, hd]; nlinarith
  · rw [e3, e4, e2, hd]; nlinarith [pow_nonneg d0 3]
  · rw [s2, hd]; nlinarith

/-- The cost of a call for the second rank, seven robots and two colours, for a column at the distance `3`, and for another one. -/
theorem cost_seven {n κ : ℕ} {v : ℝ} (h7 : n = 7) (hκ : κ = 2) (hu : OnCol n v) (hf : Foll n v) :
    0.02462 ≤ cost n κ v 2 ∧ ((v = 3 ∨ v = -3) ∨ 0.0527 ≤ cost n κ v 2) := by
  subst h7 hκ
  obtain ⟨i, s, hi, hin, hs, e1⟩ := col_offset ((base_odd (by decide)).2 rfl) hu (own_mid v) hf
  have ea : |v - 0| = i := by rw [sub_zero, e1]; rcases hs with rfl | rfl <;> simp
  obtain ⟨n1, n2, n3⟩ := numbers
  have hc : cost 7 2 v 2 = (Real.sin (2 * i * (Real.pi / 14)) - Real.sin ((2 * i - 1) * (Real.pi / 14))) / 3 := by
    unfold cost ang; rw [ea]; push_cast; congr 3 <;> ring
  have cs : ∀ {y y' : ℝ}, y = Real.pi / 2 - y' → Real.sin y = Real.cos y' := fun h => by rw [h, Real.sin_pi_div_two_sub]
  rw [hc]
  have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl
  · rw [show (2 * ((1 : ℕ) : ℝ)) * (Real.pi / 14) = 2 * (Real.pi / 14) by push_cast; ring, show (2 * ((1 : ℕ) : ℝ) - 1) * (Real.pi / 14) = Real.pi / 14 by push_cast; ring]
    norm_num at *
    exact ⟨by linarith, .inr (by linarith)⟩
  · rw [cs (y' := 3 * (Real.pi / 14)) (by push_cast; ring), cs (y := (2 * ((2 : ℕ) : ℝ) - 1) * (Real.pi / 14)) (y' := 4 * (Real.pi / 14)) (by push_cast; ring)]
    norm_num at *
    exact ⟨by linarith, .inr (by linarith)⟩
  · rw [cs (y' := Real.pi / 14) (by push_cast; ring), cs (y := (2 * ((3 : ℕ) : ℝ) - 1) * (Real.pi / 14)) (y' := 2 * (Real.pi / 14)) (by push_cast; ring)]
    refine ⟨by norm_num at *; linarith, .inl ?_⟩
    rcases hs with rfl | rfl
    · left; rw [e1]; norm_num
    · right; rw [e1]; norm_num

/-- **Three different columns cost more than `1/10`.** -/
theorem three_cost {n κ : ℕ} {v₁ v₂ v₃ : ℝ} (h7 : n = 7) (hκ : κ = 2) (h1 : OnCol n v₁ ∧ Foll n v₁) (h2 : OnCol n v₂ ∧ Foll n v₂) (h3 : OnCol n v₃ ∧ Foll n v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) : 1 / 10 < cost n κ v₁ 2 + cost n κ v₂ 2 + cost n κ v₃ 2 := by
  obtain ⟨a1, b1⟩ := cost_seven h7 hκ h1.1 h1.2
  obtain ⟨a2, b2⟩ := cost_seven h7 hκ h2.1 h2.2
  obtain ⟨a3, b3⟩ := cost_seven h7 hκ h3.1 h3.2
  norm_num at a1 b1 a2 b2 a3 b3 ⊢
  rcases b1 with b1 | b1
  · rcases b2 with b2 | b2
    · rcases b3 with b3 | b3
      · exfalso
        rcases b1 with rfl | rfl <;> rcases b2 with rfl | rfl <;> rcases b3 with rfl | rfl <;> simp_all
      · linarith
    · linarith
  · linarith

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l f : Fin w.1.n} {s T : ℕ} {B : ℝ}
  {a : ℕ → Fin w.1.n} {k : ℕ → ℕ} {L : ℕ → ℝ} {u t : ℕ → ℕ}

/-- **Seven robots, two colours: three different followers are not called wrongly at a price while a further follower waits within `1/10`.** -/
theorem Chain.not_three (H : Chain r α c l f B s T 3 a k L u t) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (C : ∀ t ≥ s, Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l) (sT : s ≤ T) (hB : (plc r α c s f).2 ≤ B + 1 / 10)
    (hk : ∀ i < 3, k i = 2) : ¬ (a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2) := by
  rintro ⟨h01, h02, h12⟩
  have hs := H.sum_le hδ hr (by omega) h2 C sT
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hk 0 (by omega), hk 1 (by omega), hk 2 (by omega)] at hs
  have D : ∀ i < 3, Fix w.1.col (plc r α c (u i)) (tgt r α c (u i)) e l := fun i hi => (C _ (H.paid i hi).1).2
  have al : ∀ i < 3, a i ≠ l := fun i hi => (H.paid i hi).2.2.al
  have co : ∀ i (hi : i < 3), OnCol w.1.n (plc r α c (u i) (a i)).1 ∧ Foll w.1.n (plc r α c (u i) (a i)).1 := fun i hi => ⟨(D i hi).onc (al i hi), (D i hi).fol (al i hi)⟩
  have ne : ∀ i j (hi : i < 3) (hj : j < 3), a i ≠ a j → (plc r α c (u i) (a i)).1 ≠ (plc r α c (u j) (a j)).1 := fun i j hi hj h h' => by
    rw [SevenSpanOdd.col_at (D i hi).hc ((D i hi).inn (al i hi)), SevenSpanOdd.col_at (D j hj).hc ((D j hj).inn (al j hj))] at h'
    have h' : ((e (a i) : ℕ) : ℝ) = (e (a j) : ℕ) := by linarith
    exact h (e.injective (Fin.ext (by exact_mod_cast h')))
  have := three_cost h7 hκ (co 0 (by omega)) (co 1 (by omega)) (co 2 (by omega)) (ne 0 1 (by omega) (by omega) h01) (ne 0 2 (by omega) (by omega) h02) (ne 1 2 (by omega) (by omega) h12)
  linarith

end seven

/-! ## What is left of `LooseTwo` -/

section final

open SevenOddEnter (Soon NearRow Held Entry)
open SevenOddLeft (LooseTwo Closed)
open SevenOddFresh (LooseMany)

/-- **`LooseTwo` with the bound on the paid calls as a further hypothesis** (STATED ONLY): if there are seven robots, no three different followers are called wrongly at a price while a further follower waits within `1/10`.
The added hypothesis is the statement of `Chain.not_three`, so nothing is lost (`two_iff`); this is not a list of the states that are missing. -/
def LoosePaid : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  (∀ t, t₁ ≤ t → t ≤ T → ¬ Closed r α c l t) →
  (∀ t, t₁ ≤ t → t ≤ T → tgt r α c t = plc r α c t → ∀ Y, ¬ NearRow r α Y t) →
  (∀ p q, t₁ ≤ p → q ≤ T → r.EpochsBetween 1 p q → ∃ t, p ≤ t ∧ t ≤ q ∧
    ((tgt r α c t = plc r α c t ∧ ∀ Y, ¬ NearRow r α Y t) ∨ ∃ i j, i ≠ j ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j)) →
  (w.1.n = 7 → ∀ f B p q a k L u t, s ≤ p → p ≤ q → (plc r α c p f).2 ≤ B + 1 / 10 → Chain r α c l f B p q 3 a k L u t → (∀ i < 3, k i = 2) →
    ¬ (a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2)) →
  ∃ Y, Soon r α c Y s T

/-- **`LooseTwo` holds if and only if `LoosePaid` does.** -/
theorem two_iff : LooseTwo ↔ LoosePaid := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨K, fun δ hδ w hn ho h2 hκ r hr α c ρ s t₁ l hE hρ hs hH hC T hT h3 h4 h5 _ => h δ hδ w hn ho h2 hκ r hr α c ρ s t₁ l hE hρ hs hH hC T hT h3 h4 h5⟩
  rintro ⟨K, h⟩
  refine ⟨K, fun δ hδ w hn ho h2 hκ r hr α c ρ s t₁ l hE hρ hs hH hC T hT h3 h4 h5 => h δ hδ w hn ho h2 hκ r hr α c ρ s t₁ l hE hρ hs hH hC T hT h3 h4 h5 ?_⟩
  intro h7 f B p q a k L u t hp hq hB H hk
  obtain ⟨hα, e, he⟩ := id hE.framed
  have hS : ∀ t ≥ s, Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have hl : Leads (plc r α c s) 0 l := hH.lead
  exact H.not_three hδ hr h7 h2 hκ (fun t ht => ⟨hS t (hp.trans ht), ho, hn, h2, w.2.2.2, fun j => ((hS t (hp.trans ht)).2 j).1, fun j => ((hS t (hp.trans ht)).2 j).2,
    SevenReturns.lead_same hn (hS s le_rfl) (hS t (hp.trans ht)) hl⟩) hq hB hk

end final

end SevenOddTwo

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
