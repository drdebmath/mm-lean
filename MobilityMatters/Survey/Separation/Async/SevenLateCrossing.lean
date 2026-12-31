module

public import MobilityMatters.Survey.Separation.Async.SevenCrossRanks
public import MobilityMatters.Survey.Separation.Async.SevenLateClear

@[expose] public section

/-!
# Seventh revision for `separation/async`: crossings by last signals of the other half do no harm, even `n ≥ 8`

Hub task 7263, which continues 7255 (`Async/SevenCrossRanks.lean`, item 2 of its list).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on
pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the
printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

`SevenCrossRanks.right_or_twice` left two exits for its third case: `Crossed`, a last signal of the other half crosses a signal, and `Twice`, a
follower of the last colour in the other half is lifted twice.  **The exit `Crossed` is removed here**, for any number of colours; the price
is two epochs more, 8 instead of 6.  `Twice` is narrowed to `Lifted` (`Lifted.twice`): the two lifts come after a *Look* of the leader `l` from its base column at
a final phase.  So **up to three colours only a last signal of the same half is left**.
A crossing itself is not excluded; it is shown that it causes no wrong signal.
**`SevenSeen.InsideEnds`, `LateRight` and `LateServiceFirst` stay OPEN.**

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: late signals are right | `SevenLateSignals.LateRight` | **OPEN**, not used here |
| ours: services come first after a fixed number of epochs | `SevenLateSignals.LateServiceFirst` | **OPEN**, not used here |
| p. 187: what a follower knows of the leaders when it obeys a signal | `leads_high` | PROVED, one *Look* (CONDITIONAL: no waiting view, no homecoming; the reading is `Reads`) |
| p. 188, LAST SIGNAL: a low lift while the other leader is on its column at `X` | `crossing` | PROVED, one *Look* (CONDITIONAL: no waiting view, no homecoming, all leaders on their base columns, two followers not below their rows under `Y`, `X < Y ≤ X + 1/3`) |
| p. 188: a final phase does not lift a low leader on its column | `lead_low` | PROVED, one *Look* (CONDITIONAL: no waiting view, no homecoming, no leader outside, every colour is on a follower, some follower is on its row, the leader is not at the reading) |
| ours: no low lift between the last *Look* of `l` and a wrong signal | `no_lift` | PROVED (CONDITIONAL: `Pair`, `Unlifted`, a wrong signal, `a₀` two epochs after the start) |
| ours: the followers of the last colour in the other half wait | `last_waits` | PROVED (CONDITIONAL: `Pair`, `Unlifted`, a wrong signal, `a₀` three epochs after the start) |
| ours: the other half excludes an older wrong signal | `barred` | PROVED (CONDITIONAL: `Pair`, `Unlifted`, not `Lifted`) |
| ours: after 8 epochs a signal is right, or a last signal of the same half, or `Lifted` | `right_or_lifted` | PROVED (CONDITIONAL: `Seen` and `Inside` on the stretch, as in `InsideEnds`; two colours or more) |
| ours: up to three colours, right or a last signal of the same half | `right_or_same` | PROVED (CONDITIONAL: the same, and at most three colours) |

`Pair` and `Unlifted` follow from `Seen` and `Inside` (`SevenSeenService.stretch`); in `Unlifted` no last signal of the half of `l` is allowed.

## The proof

Let `f` obey a wrong signal of `l` under `Y` at the time `t`, and let `l` have read `X` at its last *Look* `a₀`.  `R` is the depth of the last row.

1. The gate of `f` is open at the time `t` only in a service, so the other leader `l'` is not far below `Y` (`leads_high`).
2. Between `a₀` and `t` a last signal needs `l` on its base column, so at `(b, X)`.  If it lifts a follower of the last colour from a height near `Y - R`
   or lower, then the gate of that follower and its reading agree on one final phase, and `l'` is on the last row (`crossing`).  From there
   no *Look* before `t` lifts `l'` (`lead_low`), against 1.  This is `no_lift`.
3. So the followers of the last colour in the other half are at `X` at the time `a₀` (`last_waits`).  Otherwise `l'` holds a signal point under `X`
   until it reads a lower `X₂`; then `l` is off its column up to `t`, and a closer follower is left on its row under `X₂`.  That such a follower
   was not lifted to `X` before uses that rows are at half and lifts at whole distances (`half_whole`).
4. With 2 and 3 for the wrong signal and for the older one before it, one lift is not enough, as in `SevenCrossRanks` (`climb`, `barred`).

## Search

Random runs of the program in exact arithmetic (about 12 CPU-minutes).  This is evidence and no proof.

* From idle starts, (8,3) and (8,4): 80,927 signals, none under a wrong reading, and no crossing.
* From planted states, first epoch only, (8,3) and (10,3): 267,142 rises of a follower of the last colour by a last signal in a leg of the other leader.  In all of them the leader of the
  riser was at least 1 lower, and no signal was obeyed in such a leg.  For (8,4) the plan of these states is impossible, so it says nothing.
* Control: the known homecoming of task 7160 is found again.

## What is left (a flat list)

1. **Last signals of the same half**, as in `Async/SevenLastThenSignal.lean`: any number of colours.
2. **`Lifted`**, for four colours or more: whether a run from a frame reaches it is open.
3. From `LateRight` to `LateServiceFirst`, `n = 6` and odd `n`: not treated here.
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

namespace SevenLateCrossing

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenSeenOver (lead_go Full)
open SevenLateSignals (last_look leg_on stands gate_both half_three obeyed_of RightSignal Reads)
open SevenLastThenSignal (Half Unlifted)
open SevenLowRanks (Bad signal waits wrong_one stays_low sees sigA_ne other_waits obeyed_unique view_unique)
open SevenCrossRanks (Fits Rise Pair last_lift final_fits rise)
open SevenLateClear (glide_pt)

/-! ## Lifts in numbers -/

/-- `SevenCrossRanks.climb` from given bounds at the time `j`: one lift is not enough to come from the last row under `Y'` to `X`, and two need
four colours. -/
theorem climb {N : ℕ} {H : Finset (Fin N)} {ρ : Fin N → ℝ} {X Y' : ℝ} {U : ℕ → Prop} {h : ℕ → Fin N → ℝ} {yy xx : ℕ → ℝ} {K : ℕ}
    (h3 : 3 ≤ H.card) (row : ∀ g ∈ H, 3 / 2 ≤ ρ g) {j a₀ : ℕ}
    (fall : ∀ i ∈ H, ∀ τ τ', j ≤ τ → τ ≤ τ' → τ' ≤ a₀ → h τ' i ≤ h τ i) {g₁ g₂ : Fin N} (m1 : g₁ ∈ H) (m2 : g₂ ∈ H)
    (hne : g₁ ≠ g₂) (w1 : h a₀ g₁ = X) (w2 : h a₀ g₂ = X) (high : ∀ τ Z, j ≤ τ → τ ≤ a₀ → Fits H ρ (h τ) Z → Z ≤ Y')
    (hY : Y' ≤ X + (K + 1 / 2) - 7 / 6) (st : ∀ τ, j ≤ τ → τ < a₀ → SevenCrossRanks.Rise H ρ K U h yy xx τ) (ja : j ≤ a₀)
    (b1 : yy j ≤ Y' - (K + 1 / 2) + 1 / 4) (b2 : xx j ≤ Y' - (K + 1 / 2) + 1 / 4) (w : yy a₀ = X) :
    4 ≤ K ∧ ∃ u₁ u₂, j ≤ u₁ ∧ u₁ < u₂ ∧ u₂ < a₀ ∧ (U u₁ ∧ yy u₁ < xx (u₁ + 1)) ∧ U u₂ ∧ yy u₂ < xx (u₂ + 1) := by
  have low : ∀ τ Z, j ≤ τ → τ ≤ a₀ → Fits H ρ (h τ) Z → X + 3 / 2 ≤ Z := fun τ Z t1 t2 F =>
    F.low row m1 m2 hne (w1 ▸ fall g₁ m1 τ a₀ t1 t2 le_rfl) (w2 ▸ fall g₂ m2 τ a₀ t1 t2 le_rfl)
  have inv : ∀ τ, j ≤ τ → τ ≤ a₀ → (yy τ ≤ X - 11 / 12 ∧ xx τ ≤ X - 11 / 12) ∨
      ((yy τ ≤ X - 5 / 12 ∧ xx τ ≤ X - 5 / 12) ∧ ∃ u₁, j ≤ u₁ ∧ u₁ < τ ∧ (U u₁ ∧ yy u₁ < xx (u₁ + 1)) ∧
        ∃ Z, Fits H ρ (h u₁) Z ∧ Z ≤ X + (K + 1 / 2) - 5 / 3) ∨
      (4 ≤ K ∧ ∃ u₁ u₂, j ≤ u₁ ∧ u₁ < u₂ ∧ u₂ < τ ∧ (U u₁ ∧ yy u₁ < xx (u₁ + 1)) ∧ U u₂ ∧ yy u₂ < xx (u₂ + 1)) := by
    refine Sys.run (.inl ⟨by linarith, by linarith⟩) fun τ t1 t2 hP => ?_
    -- a bound on place and target is kept, except by a lift
    have keep : ∀ B, yy τ ≤ B ∧ xx τ ≤ B → (yy (τ + 1) ≤ B ∧ xx (τ + 1) ≤ B) ∨ (yy (τ + 1) = yy τ ∧ yy τ < xx (τ + 1) ∧ U τ ∧
        ∃ Z, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ |yy τ - (Z - (k + 1 / 2))| ≤ 1 / 4 ∧ xx (τ + 1) ≤ Z - (k + 1 / 2) + 1 / 4 ∧ Fits H ρ (h τ) Z) := by
      rintro B ⟨p1, p2⟩
      rcases st τ (by omega) t2 with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2⟩ | h'
      · refine .inl ⟨?_, by rw [e2]; exact p2⟩
        rw [e1]
        nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)]
      · exact .inl ⟨by rw [e1]; exact p1, e2.trans p1⟩
      · exact .inr h'
    rcases hP with hP | ⟨hP, u₁, u1, u2, hu, Z₁, F₁, hZ₁⟩ | ⟨hK, u₁, u₂, u1, u2, u3, hu⟩
    · rcases keep _ hP with h' | ⟨e1, e2, hU, Z, m, m1, m2, e3, e4, F⟩
      · exact .inl h'
      have e3 := abs_le.1 e3
      have hZ := high τ Z (by omega) t2.le F
      rcases m2.eq_or_lt with rfl | m2
      · exact .inl ⟨by rw [e1]; exact hP.1, by linarith⟩
      have m2 : (m : ℝ) + 1 ≤ K := by exact_mod_cast m2
      exact .inr (.inl ⟨⟨by rw [e1]; linarith [hP.1], by linarith [e3.1, hP.1]⟩, τ, t1, Nat.lt_succ_self τ, ⟨hU, e2⟩, Z, F,
        by linarith [e3.1, hP.1]⟩)
    · rcases keep _ hP with h' | ⟨e1, e2, hU, Z, m, m1, m2, e3, e4, F⟩
      · exact .inr (.inl ⟨h', u₁, u1, by omega, hu, Z₁, F₁, hZ₁⟩)
      by_cases hK : 4 ≤ K
      · exact .inr (.inr ⟨hK, u₁, τ, u1, u2, Nat.lt_succ_self τ, hu, hU, e2⟩)
      right; left
      have hK : (K : ℝ) ≤ 3 := by exact_mod_cast (by omega : K ≤ 3)
      have e3 := abs_le.1 e3
      have h5 := low τ Z (by omega) t2.le F
      have h6 := F₁.mono F h3 fun g hg => fall g hg u₁ τ (by omega) u2.le t2.le
      have m1 : 2 ≤ m := by
        by_contra hx
        obtain rfl : m = 1 := by omega
        norm_num at e3
        linarith [e3.1, hP.1]
      have m1 : (2 : ℝ) ≤ m := by exact_mod_cast m1
      exact ⟨⟨by rw [e1]; exact hP.1, by linarith⟩, u₁, u1, by omega, hu, Z₁, F₁, hZ₁⟩
    · exact .inr (.inr ⟨hK, u₁, u₂, u1, u2, by omega, hu⟩)
  rcases inv a₀ ja le_rfl with ⟨hP, -⟩ | ⟨⟨hP, -⟩, -⟩ | hP
  · linarith
  · linarith
  · exact hP

/-! ## One half with a wrong signal and an older one -/

section half

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H F : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R : ℝ} {s T : ℕ}

/-- **What the other half has to exclude**, as `SevenCrossRanks.Excluded` but with the whole older wrong signal: `f` obeys a wrong signal at `t`,
`c` obeyed one at an older time `k`, the leader `q` looks in between and sees no service, and a follower of the other half has the last colour. -/
def Barred (r : SepERun (axesAt δ) program w.1 w.junk) (H F : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (R : ℝ) (T T' m m' : ℕ) : Prop :=
  ∀ a₀ t X Y f, m ≤ a₀ → t ≤ T' → Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f → ∀ u k X' Y' c j g, m' ≤ u →
    Bad r H q a d ρ κ h z p v p' v' T u k X' Y' c → k ≤ j → j < a₀ → Y' ≤ X + R - 7 / 6 → r.Looks j q →
    (¬ ∃ Ξ, View H a d ρ κ (h j) Ξ (p j) (v j) (p' (j + 1)) (v' (j + 1))) → g ∈ F → g ∉ H → ρ g = R → False

section S

variable (S : Half r H q a d ρ κ h z p v p' v' R s T)

include S

/-- **No wrong signal in a leg at whose start the followers of the half with the last colour wait**, if the other half excludes it. -/
theorem inner (ha : ∀ g ∈ H, a g ≠ 0) (hL : SevenLowRanks.Sees r H F q a d ρ κ h p v p' v' R s T) (hHF : H ⊆ F) (h3 : 3 ≤ H.card)
    {s₀ s₁ s₂ s₃ T' : ℕ} (hs : s ≤ s₀) (h01 : s₀ ≤ s₁) (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hX : Barred r H F q a d ρ κ h z p v p' v' R T T' s₃ s₁) {a₀ : ℕ} {X : ℝ}
    (h₀ : s₃ ≤ a₀) (W : ∀ g ∈ H, ρ g = R → h a₀ g = X) : ∀ t f Y, t ≤ T' → ¬ Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f := by
  have e2 := E₂.1
  have e3 := E₃.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro f Y htT B
  have first : ∀ k, a₀ < k → k < t → ∀ c ∈ H, r.Looks k c → z (k + 1) c ≠ h k c → ∀ Y',
      Obeyed H a d ρ (h k) c Y' (p k) (v k) (z (k + 1) c) → Y' = X := fun k k1 k2 c hc hl hz Y' O => by
    by_contra hne
    exact ih k k2 c Y' (by omega) ⟨k1, k2.trans B.tT, B.lq, fun j j1 j2 => B.no j j1 (by omega), B.V, hc, hl, hz, O, hne⟩
  have aT := B.lt.trans B.tT
  obtain ⟨-, up, wt, -⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B
  obtain ⟨c, hc, c', hc', -, hcf', k, Y', u, X', k1, k2, k3, k4, k5, L, B', k6, k7⟩ := wrong_one S hs h01 hd E₂ E₃ h₀ h3 B first
  have w' := (wt c' hc' hcf').1
  have rc := S.geo.row c hc
  obtain ⟨j, j1, j2, jl, ⟨⟨g, hg, gR⟩, Ξ, hj⟩, jV⟩ := SevenCrossRanks.called S ha hL hs hd (show s₀ ≤ k by omega) k3 aT L B.V hc' k7 w'
  by_cases hgH : g ∈ H
  · have a1 := abs_le.1 (hj g hg)
    have a2 := abs_le.1 (hj c' (hHF hc'))
    have hd' : ∀ i, k ≤ i → i ≤ T → ∀ g ∈ H, z i g ≤ h i g := fun i i1 i2 => hd i (by omega) i2
    have a3 := S.fall hgH (show s ≤ j by omega) j2.le aT.le fun i i1 i2 => hd' i (by omega) i2
    have a4 := S.fall hc' (show s ≤ k by omega) j1 (by omega) hd'
    rw [W g hgH gR] at a3
    rw [gR] at a1
    linarith [a1.2, a2.1]
  · exact hX a₀ t X Y f h₀ htT B u k X' Y' c j g k1 B' j1 j2 (by linarith) jl jV hg hgH gR

/-- **No wrong signal from the fifth epoch on**, if the other half excludes it. -/
theorem no_bad (ha : ∀ g ∈ H, a g ≠ 0) (hL : SevenLowRanks.Sees r H F q a d ρ κ h p v p' v' R s T) (hHF : H ⊆ F) (h3 : 3 ≤ H.card)
    {s₀ s₁ s₂ s₃ s₄ s₅ T' : ℕ} (hs : s ≤ s₀) (h01 : s₀ ≤ s₁) (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅)
    (hX : Barred r H F q a d ρ κ h z p v p' v' R T T' s₃ s₁) {a₀ : ℕ} {X : ℝ} (h₀ : s₅ ≤ a₀) :
    ∀ t f Y, t ≤ T' → ¬ Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f := by
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have e5 := E₅.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro f Y htT B
  have first : ∀ k, a₀ < k → k < t → ∀ c ∈ H, r.Looks k c → z (k + 1) c ≠ h k c → ∀ Y',
      Obeyed H a d ρ (h k) c Y' (p k) (v k) (z (k + 1) c) → Y' = X := fun k k1 k2 c hc hl hz Y' O => by
    by_contra hne
    exact ih k k2 c Y' (by omega) ⟨k1, k2.trans B.tT, B.lq, fun j j1 j2 => B.no j j1 (by omega), B.V, hc, hl, hz, O, hne⟩
  have aT := B.lt.trans B.tT
  obtain ⟨-, up, wt, -⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B
  obtain ⟨c, hc, c', hc', hne, hcf', k, Y', u, X', k1, k2, k3, k4, k5, -, B', k6, -⟩ :=
    wrong_one S hs (show s₀ ≤ s₃ by omega) hd E₄ E₅ h₀ h3 B first
  -- the older signal, to `c`, is wrong too; `c` has not the last colour, and the others wait at the start of that leg
  refine inner S ha hL hHF h3 hs h01 hd E₂ E₃ hX k1 (fun g hg gR => ?_) k c Y' (by have := B.lt; omega) B'
  by_cases hgc : g = c
  · exfalso
    subst hgc
    have a1 := S.fall hc' (show s ≤ k by omega) k3.le aT.le fun i i1 i2 => hd i (by omega) i2
    have a2 := S.geo.row c' hc'
    linarith [(wt c' hc' hcf').1]
  · exact ((waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B').2.2.1 g hg hgc).1

end S

end half
/-! ## One *Look* -/

section look

variable {n m : ℕ} {x x₀ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l l' : Fin n} {b b' σ ρ Ξ X Y : ℝ} {z : ℝ × ℝ}
  {a : Fin m} {k : ℕ}

/-- Two followers of one half that are off their rows on the same side call the same base; if all robots off their rows have one colour,
they are one robot. -/
theorem same_side (ho : ¬ Odd n) (hb : Base n b) {R : GridView m} {K : Finset (Fin m)}
    (hC : ∀ q ∈ R, Foll n q.1.1 → off K Ξ q ≠ 0 → ∃ β, Calls n K R Ξ q β)
    (hS : ∀ q ∈ R, ∀ q' ∈ R, Foll n q.1.1 → Foll n q'.1.1 → off K Ξ q ≠ 0 → off K Ξ q' ≠ 0 → q.2 = q'.2)
    {g g' : (ℝ × ℝ) × Fin m} (hg : g ∈ R) (hg' : g' ∈ R) (f1 : Foll n g.1.1) (f2 : Foll n g'.1.1) (c1 : OnCol n g.1.1)
    (c2 : OnCol n g'.1.1) (o1 : Own b g.1.1) (o2 : Own b g'.1.1)
    (h : (0 < off K Ξ g ∧ 0 < off K Ξ g') ∨ (off K Ξ g < 0 ∧ off K Ξ g' < 0)) : g.1.1 = g'.1.1 := by
  have n1 : off K Ξ g ≠ 0 := by rcases h with h | h; exacts [h.1.ne', h.1.ne]
  have n2 : off K Ξ g' ≠ 0 := by rcases h with h | h; exacts [h.2.ne', h.2.ne]
  obtain ⟨b₁, hb₁, cl₁, s1⟩ := hC g hg f1 n1
  obtain ⟨b₂, hb₂, cl₂, s2⟩ := hC g' hg' f2 n2
  have hcol := hS g hg g' hg' f1 f2 n1 n2
  have hbb : b₁ = b₂ := by
    rcases h with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have a1 := (s1.resolve_left fun h => absurd k1 (not_lt.2 h.1.le)).2
      have a2 := (s2.resolve_left fun h => absurd k2 (not_lt.2 h.1.le)).2
      by_contra hne
      rcases (base_even ho).1 hb with rfl | rfl <;> rcases (base_even ho).1 hb₁ with rfl | rfl <;>
        rcases (base_even ho).1 hb₂ with rfl | rfl <;>
        first
          | exact absurd rfl hne
          | exact absurd o1 a1
          | exact absurd o2 a2
    · have a1 := (s1.resolve_right fun h => absurd k1 (not_lt.2 h.1.le)).2
      have a2 := (s2.resolve_right fun h => absurd k2 (not_lt.2 h.1.le)).2
      rw [← own_unique hb hb₁ c1 o1 a1, ← own_unique hb hb₂ c2 o2 a2]
  subst hbb
  exact dist_one ho hb₁ c1 c2 (le_antisymm (cl₁ g' hg' f2 hcol.symm) (cl₂ g hg f1 hcol))

/-- **A final phase in any view that holds the half of `b`**, with heights from `v`: the half fits it. -/
theorem fits_of (h₀ : Team x₀ col e) (h : Team x col e) (ho : ¬ Odd n) (hb : Base n b) {S : GridView m} {v : ℝ}
    (hC : ∀ q ∈ S, Foll n q.1.1 → |off (palette col) Ξ q| ≤ 1 / 4 ∧ (off (palette col) Ξ q ≠ 0 → ∃ β, Calls n (palette col) S Ξ q β))
    (hS : ∀ q ∈ S, ∀ q' ∈ S, Foll n q.1.1 → Foll n q'.1.1 → off (palette col) Ξ q ≠ 0 → off (palette col) Ξ q' ≠ 0 → q.2 = q'.2)
    (mg : ∀ g ∈ halfOf x₀ b, (((x g).1, (x g).2 - v), col g) ∈ S) :
    Fits (halfOf x₀ b) (below col) (fun g => (x g).2) (Ξ + v) := by
  have og : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - v), col g) = (x g).2 - (Ξ + v - below col g) := fun g => by
    unfold off row below; simp only; ring
  have hm : ∀ {g}, g ∈ halfOf x₀ b → Foll n (x g).1 ∧ Own b (x g).1 := fun hg => (same_half h₀ h).1 hg
  refine ⟨fun g hg => ?_, fun g hg g' hg' hne => ?_⟩
  · rw [← og]; exact (hC _ (mg g hg) (hm hg).1).1
  · have key := fun hh => hne (h.foll_inj (hm hg).1 (hm hg').1 (same_side ho hb (fun q hq hf => (hC q hq hf).2) hS (mg g hg) (mg g' hg')
      (hm hg).1 (hm hg').1 (h.onCol (hm hg).1) (h.onCol (hm hg').1) (hm hg).2 (hm hg').2 hh))
    rw [og, og] at key
    exact ⟨fun h9 => key (.inl ⟨sub_pos.2 h9.1, sub_pos.2 h9.2⟩), fun h9 => key (.inr ⟨sub_neg.2 h9.1, sub_neg.2 h9.2⟩)⟩

/-- **A signal is obeyed only in a service**: when a follower reads a signal under `Ξ` and moves, no leader is far below `Ξ`. -/
theorem leads_high (h : Team x col e) (hn : 6 ≤ n) (hn2 : ¬ Odd n) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (Rd : Reads col x b Ξ l i k) :
    ∀ β p, Leads x β p → Ξ - 2 / 3 ≤ (x p).2 := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have inn : ∀ {g}, Foll n (x g).1 → Inner n (x g).1 := fun hg b hb hw => h.not_foll ⟨hb, hw⟩ hg
  have hu := inn hi
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
  obtain ⟨σ₁, A₁, D₁, hσ₁, hA₁, hD₁, hN₁, -, F₁⟩ := sig_form Rd.lead.1 (h.onCol hi) Rd.own hi Rd.k1 Rd.k2
  have hxl : (x l).1 ≠ b := by rw [Rd.point, F₁]; rcases hσ₁ with rfl | rfl <;> intro h9 <;> simp only at h9 <;> linarith
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨⟨c₀, hc₀, fc, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b₁, hb₁, q, hq, hnear, Ξ₁, k₁, ⟨hs1, k1, k2, ho₁, -, -⟩, r1, r2, rfl⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨haw, ht⟩ | ⟨hno, -⟩⟩
  · obtain ⟨l₁, -, rfl⟩ := (hQ q).1 hq
    have hb := Rd.lead.1
    obtain rfl := own_unique hb hb₁ (h.onCol hi) Rd.own ho₁
    obtain rfl := h.lead_one Rd.lead ⟨hb₁, wide_of_near hnear⟩
    have li : l ≠ i := fun e' => hu b hb (e' ▸ Rd.lead.2)
    obtain ⟨P, hP⟩ : ∃ P, P = Paint n fc (insert (((x i).1, (0 : ℝ)), c₀) Q) := ⟨_, rfl⟩
    rw [← hP] at hS
    have mI : (((x i).1, (0 : ℝ)), c₀) ∈ P := by
      rw [hP]
      refine Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, ?_⟩
      have : Inner n ((((x i).1, (0 : ℝ)), c₀) : (ℝ × ℝ) × Fin m).1.1 := hu
      rw [ite_eq_left this]
    have mF : ∀ {g}, Foll n (x g).1 → g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ P := fun {g} hg hgi => by
      rw [hP]
      refine Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hgi), ?_⟩
      have : Inner n ((lower (x i).2 x g, col g) : (ℝ × ℝ) × Fin m).1.1 := inn hg
      rw [ite_eq_left this]; rfl
    have mL : ∀ {β p}, Leads x β p → ∃ a, (((x p).1, (x p).2 - (x i).2), a) ∈ P := fun {β p} hp => by
      rw [hP]
      exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem fun e' => hu β hp.1 (e' ▸ hp.2)), rfl⟩⟩
    have all : ∀ q ∈ P, q = (((x i).1, (0 : ℝ)), if Inner n (x i).1 then c₀ else fc ((x i).1, 0)) ∨
        ∃ j, j ≠ i ∧ q = (((x j).1, (x j).2 - (x i).2), if Inner n (x j).1 then col j else fc ((x j).1, (x j).2 - (x i).2)) := by
      intro q hq
      rw [hP] at hq
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact .inl rfl
      · obtain ⟨j, hj, rfl⟩ := (hQ q').1 hq'
        exact .inr ⟨j, hj, rfl⟩
    -- heights from the ground
    have pt : x l = sig n (palette col).card b (Ξ₁ + (x i).2) (x i).1 k₁ := by
      have a1 := congrArg Prod.fst hs1
      have a2 := congrArg Prod.snd hs1
      unfold sig at a1 a2 ⊢
      refine Prod.ext a1 ?_
      have a2 : (x l).2 - (x i).2 = _ := a2
      simp only at a2 ⊢
      linarith
    obtain ⟨eΞ, -, ek⟩ := signals_decode (K := palette col) (T := ((x i).1, 0)) (T' := ((x i).1, 0)) (l := x l) hb
      (h.onCol hi) (h.onCol hi) (Q := ∅) (Q' := ∅) ⟨pt, k1, k2, ho₁, hi, by simp⟩ ⟨Rd.point, Rd.k1, Rd.k2, Rd.own, hi, by simp⟩
    subst ek
    have eΞ' : Ξ₁ = Ξ - (x i).2 := by linarith
    subst eΞ'
    have s1 : (x l).1 = b + σ₁ * A₁ := by rw [Rd.point, F₁]
    have s2 : (x l).2 = Ξ - D₁ := by rw [Rd.point, F₁]
    obtain ⟨hSn, Ξ₀, hSr⟩ := hS
    obtain ⟨al, hal⟩ := mL Rd.lead
    -- a ray and the circle about `(b, Ξ)`
    have sq : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → ∀ y : ℝ, (σ * y) ^ 2 = y ^ 2 := by
      rintro σ (rfl | rfl) y <;> ring
    have reach : Reach n (palette col) P b Ξ₀ ((x l).1, (x l).2 - (x i).2) → Ξ₀ + (x i).2 ≤ Ξ ∧ Ξ ≤ Ξ₀ + (x i).2 + 1 / 3 ∧
        ∃ q ∈ P, Foll n q.1.1 ∧ Own b q.1.1 ∧ OnCol n q.1.1 ∧ q.2 ∈ palette col ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
          (x l).1 - b = s * ((sigOf n (palette col) b Ξ₀ q).1 - b) ∧ (x l).2 - (x i).2 - Ξ₀ = s * ((sigOf n (palette col) b Ξ₀ q).2 - Ξ₀) := by
      intro hR
      obtain ⟨q, hqP, hqf, hqo, ⟨s, s0, s1', a1, a2⟩, -⟩ := hR.resolve_left fun h1 => hxl (congrArg Prod.fst h1)
      have hqc : OnCol n q.1.1 ∧ q.2 ∈ palette col := by
        rcases all q hqP with rfl | ⟨j, -, rfl⟩
        · exact ⟨h.onCol hi, by simp only [hu, ite_true]; exact hc₀⟩
        · have hj : Foll n (x j).1 := hqf
          exact ⟨h.onCol hj, by simp only [inn hj, ite_true]; exact mem_palette col j⟩
      have a1₀ := a1
      have a2₀ := a2
      obtain ⟨σ', A', D', hσ', -, hD', hN', -, F'⟩ := sig_form hb hqc.1 hqo hqf (rk_pos hqc.2) (rk_le (palette col) q.2)
      unfold sigOf at a1 a2
      rw [F' Ξ₀] at a1 a2
      simp only at a1 a2
      obtain ⟨c1, c2⟩ := SevenLateSignals.two_circles (Ξ := Ξ - (x i).2) (Ξ' := Ξ₀) (A := σ₁ * A₁) (A' := σ' * A') hD₁ hD'
        (by rw [sq hσ₁, hN₁]) (by rw [sq hσ', hN']) s0 s1' (by linarith) (by linarith)
      exact ⟨by linarith, by linarith, q, hqP, hqf, hqo, hqc.1, hqc.2, s, s0, s1', a1₀, a2₀⟩
    rcases hSr with ⟨-, -, I3⟩ | ⟨-, I2⟩
    · -- a service: every leader is on a ray under `Ξ₀`
      obtain ⟨c1, c2, -⟩ := reach (I3 b hb _ hal Rd.lead.2)
      intro β p hp
      obtain ⟨ap, hap⟩ := mL hp
      rcases I3 β hp.1 _ hap hp.2 with h1 | ⟨q, hqP, hqf, hqo, ⟨s, s0, s1', -, a2⟩, -⟩
      · have := congrArg Prod.snd h1
        simp only at this
        linarith
      · have hqc : OnCol n q.1.1 ∧ q.2 ∈ palette col := by
          rcases all q hqP with rfl | ⟨j, -, rfl⟩
          · exact ⟨h.onCol hi, by simp only [hu, ite_true]; exact hc₀⟩
          · have hj : Foll n (x j).1 := hqf
            exact ⟨h.onCol hj, by simp only [inn hj, ite_true]; exact mem_palette col j⟩
        obtain ⟨σ', A', D', hσ', -, hD', hN', -, F'⟩ := sig_form hp.1 hqc.1 hqo hqf (rk_pos hqc.2) (rk_le (palette col) q.2)
        unfold sigOf at a2
        rw [F' Ξ₀] at a2
        simp only at a2
        have : D' ≤ 1 / 3 := by nlinarith [sq_nonneg A']
        nlinarith
    · -- a final phase: the follower is on the row to which it is sent
      exfalso
      obtain ⟨hr, hR⟩ : (∀ q ∈ P, Foll n q.1.1 → Right (palette col) Ξ₀ q) ∧
          Reach n (palette col) P b Ξ₀ ((x l).1, (x l).2 - (x i).2) := by
        rcases I2 b hb _ hal Rd.lead.2 with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨hr, h1 | ⟨-, h1, -⟩⟩
        · exact absurd h1 hxl
        · exact absurd (congrArg Prod.fst h1) hxl
        · exact absurd h1 hxl
        · exact ⟨hr, h1⟩
        · exact absurd h1 hxl
      obtain ⟨c1, c2, q, hqP, hqf, hqo, hqc, hqk, s, s0, s1', a1, a2⟩ := reach hR
      -- the two readings are one
      obtain ⟨g, hgm, hgi⟩ := Finset.exists_mem_ne (show 1 < (halfOf x b).card by have := half_two h hn2 hn hb; omega) i
      obtain ⟨hgf, hgo⟩ := mem_half.1 hgm
      have e1 : (x g).2 - (x i).2 = rowOf col Ξ₀ g := hr _ (mF hgf hgi) hgf
      have hrow := rowOf_le col 0 g
      have hr1 : ∀ Y, rowOf col Y g = Y + rowOf col 0 g := fun Y => by unfold rowOf row; ring
      have eΞ₀ : Ξ₀ = Ξ - (x i).2 := by
        rw [hr1] at e1
        rcases Rd.half g hgf hgo hgi with h2 | h2
        · linarith
        · rw [hr1] at h2; linarith
      subst eΞ₀
      have own := hr _ mI hi
      unfold Right at own
      simp only at own
      have pt₀ : sig n (palette col).card b (Ξ - (x i).2) (x i).1 k₁ = ((x l).1, (x l).2 - (x i).2) := by
        rw [F₁]; exact Prod.ext s1.symm (by simp only; linarith)
      obtain ⟨eq1, eq2⟩ : q.1.1 = (x i).1 ∧ rk (palette col) q.2 = k₁ := by
        obtain ⟨σ', A', D', hσ', -, hD', hN', -, F'⟩ := sig_form hb hqc hqo hqf (rk_pos hqk) (rk_le (palette col) q.2)
        have b1' := a1
        have b2' := a2
        unfold sigOf at b1' b2'
        rw [F' _] at b1' b2'
        simp only at b1' b2'
        have hs2 : s ^ 2 = 1 := by
          have e3 : (σ₁ * A₁) ^ 2 + D₁ ^ 2 = s ^ 2 * ((σ' * A') ^ 2 + D' ^ 2) := by
            have e4 : σ₁ * A₁ = s * (σ' * A') := by linarith
            have e5 : D₁ = s * D' := by linarith
            rw [e4, e5]; ring
          rw [sq hσ₁, sq hσ', hN₁, hN'] at e3
          linarith
        have hs1' : s = 1 := by nlinarith
        subst hs1'
        have e6 : sig n (palette col).card b (Ξ - (x i).2) q.1.1 (rk (palette col) q.2) =
            sig n (palette col).card b (Ξ - (x i).2) (x i).1 k₁ := by
          rw [pt₀, F']; exact Prod.ext (by simp only; linarith) (by simp only; linarith)
        obtain ⟨-, e7, e8⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (q.1.1, 0)) (T' := ((x i).1, 0)) hb hqc (h.onCol hi)
          ⟨rfl, rk_pos hqk, rk_le _ _, hqo, hqf, by simp⟩ ⟨e6, k1, k2, ho₁, hi, by simp⟩
        exact ⟨e7, e8⟩
      have eq3 : q.2 = c₀ := by
        rcases all q hqP with rfl | ⟨j, hj, rfl⟩
        · simp only [hu, ite_true]
        · exfalso
          have hjf : Foll n (x j).1 := hqf
          exact hj (h.foll_inj hjf hi eq1)
      apply stay
      rw [← eq2, eq3, ← own]
  · exact absurd ht stay
  · exact absurd ht stay
  · exact absurd ⟨b, Rd.lead.1, _, hQ.mem fun e' => hu b Rd.lead.1 (e' ▸ Rd.lead.2), Rd.lead.2, hxl⟩ hno

/-- **A last signal in the other half while the leader `l` is on its base column at `X`**, with two followers of its own half that are not below
their rows under a `Y > X`: if the follower `i` of the other half is low and gets a higher target, then the reading is a `Z` between `Y` and
`Y + 1/2`, the other leader is on the last row under `Z`, and both leaders have the last colour. -/
theorem crossing (h₀ : Team x₀ col e) (h : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, SevenOver.WaitX x H)
    (hH : ¬ ∃ H, SevenOver.HomeX x H) (hlead : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hl : Leads x b l)
    (hl' : Leads x b' l') (hi : Foll n (x i).1) (hio : ¬ Own b (x i).1) (hT : SevenMixed.Turn col x i σ z) (hz : (x i).2 < z.2)
    (hall : ∀ β p, Leads x β p → (x p).1 = β) (hX : (x l).2 = X) (XY : X < Y) (YX : Y ≤ X + 1 / 3) (h3 : 3 ≤ (halfOf x₀ b).card)
    {c₁ c₂ : Fin n} (m₁ : c₁ ∈ halfOf x₀ b) (m₂ : c₂ ∈ halfOf x₀ b) (hne : c₁ ≠ c₂) (lo₁ : Y - below col c₁ ≤ (x c₁).2)
    (lo₂ : Y - below col c₂ ≤ (x c₂).2) (hy : (x i).2 ≤ Y - ((palette col).card + 1 / 2) + 1 / 4) :
    ∃ Z, Y ≤ Z ∧ Z ≤ Y + 1 / 2 ∧ (x l').2 = Z - ((palette col).card + 1 / 2) ∧ rk (palette col) (col l) = (palette col).card ∧
      rk (palette col) (col l') = (palette col).card := by
  obtain ⟨Q, σ', β, t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have inn : ∀ {g}, Foll n (x g).1 → Inner n (x g).1 := fun hg b hb hw => h.not_foll ⟨hb, hw⟩ hg
  have hu := inn hi
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz']; unfold partWay; simp only; ring
  have stay : t ≠ ((x i).1, 0) := fun h => by rw [ez, h] at hz; simp at hz
  have t0 : 0 < t.2 := by
    by_contra hx
    rw [ez] at hz
    nlinarith
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨⟨c₀, hc₀, fc, hfc, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b₁, hb₁, q, hq, hn, Ξ, k, ⟨hs1, k1, k2, ho₁, -⟩, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, k, hk, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨p, -, rfl⟩ := (hQ q).1 hq
    have s1 : (x p).1 = (sig n (palette col).card b₁ Ξ (x i).1 k).1 := by have h9 := congrArg Prod.fst hs1; exact h9
    obtain ⟨σ, A, D, hσ, hA0, -, -, -, F⟩ := sig_form hb₁ (h.onCol hi) ho₁ hi k1 k2
    rw [F Ξ] at s1
    simp only at s1
    have := hall b₁ p ⟨hb₁, wide_of_near hn⟩
    rcases hσ with rfl | rfl <;> linarith
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  have hb := hl.1
  have li : l ≠ i := fun e' => hu b hb (e' ▸ hl.2)
  have li' : l' ≠ i := fun e' => hu b' hl'.1 (e' ▸ hl'.2)
  have hm : ∀ {g}, g ∈ halfOf x₀ b → Foll n (x g).1 ∧ Own b (x g).1 := fun hg => (same_half h₀ h).1 hg
  have hgi : ∀ {g}, g ∈ halfOf x₀ b → g ≠ i := fun hg e' => hio (e' ▸ (hm hg).2)
  have hbb : ∀ {β}, Base n β → ¬ Own b (x i).1 → Own β (x i).1 → β = b' := fun {β} hβ h1 h2 => by
    obtain ⟨p, hp⟩ := h.lead_ex hβ
    rcases hlead β p hp with ⟨rfl, -⟩ | ⟨h9, -⟩
    · exact absurd h2 h1
    · exact h9
  -- the view with the colour `k` for the robot itself
  obtain ⟨R, hRR⟩ : ∃ R, R = insert (((x i).1, (0 : ℝ)), k) Q := ⟨_, rfl⟩
  rw [← hRR] at hR hRep
  have mi : (((x i).1, (0 : ℝ)), k) ∈ R := by rw [hRR]; exact Finset.mem_insert_self _ _
  have mg : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ R := fun {g} hg => by
    rw [hRR]; exact Finset.mem_insert_of_mem (hQ.mem hg)
  have allR : ∀ q ∈ R, q = (((x i).1, (0 : ℝ)), k) ∨ ∃ j, j ≠ i ∧ q = (((x j).1, (x j).2 - (x i).2), col j) := fun q hq => by
    rw [hRR] at hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact .inl rfl
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      exact .inr ⟨j, hj, rfl⟩
  have hP := hR.1
  have F := fits_of h₀ h ho hb (S := R) (v := (x i).2) (Ξ := Ξ) (fun q hq hf => hP.1.2.1 q hq hf) (fun q hq q' hq' f1 f2 => hP.2 q hq q' hq' f1 f2)
    fun g hg => mg (hgi hg)
  have highY : ∀ Z, Fits (halfOf x₀ b) (below col) (fun g => (x g).2) Z → Y ≤ Z := fun Z F => by
    by_contra hx
    exact (F.2 c₁ m₁ c₂ m₂ hne).1 ⟨by linarith, by linarith⟩
  have top : ∀ {c Z}, c ∈ palette col → Y ≤ Z → |(x i).2 - (Z - (rk (palette col) c + 1 / 2))| ≤ 1 / 4 →
      rk (palette col) c = (palette col).card ∧ Z ≤ Y + 1 / 2 := fun {c Z} hc h1 h2 => by
    have h2 := abs_le.1 h2
    have h4 : (palette col).card ≤ rk (palette col) c := by
      by_contra hx
      have : (rk (palette col) c : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast not_le.1 hx
      linarith [h2.1]
    have h5 := le_antisymm (rk_le (palette col) c) h4
    refine ⟨h5, ?_⟩
    rw [h5] at h2
    linarith [h2.1]
  have YZ := highY _ F
  obtain ⟨rk1, ZY⟩ := top (Z := Ξ + (x i).2) hk YZ (by
    have h9 := (hP.1.2.1 _ mi hi).1
    unfold off row at h9
    simp only at h9
    rw [show (x i).2 - (Ξ + (x i).2 - (rk (palette col) k + 1 / 2)) = 0 - (Ξ - (rk (palette col) k + 1 / 2)) by ring]
    exact h9)
  -- the leader `l` is neither at the reading nor on a row
  have noX : ∀ k' : ℕ, 1 ≤ k' → (x l).2 - (x i).2 ≠ row Ξ k' := fun k' h1 h2 => by
    have : (1 : ℝ) ≤ k' := by exact_mod_cast h1
    unfold row at h2
    linarith
  have noX' : (x l).2 - (x i).2 ≠ Ξ := fun h2 => by linarith
  unfold Reply at hRep
  rcases hRep with ⟨-, ht⟩ | ⟨hL, hRep⟩
  · exact absurd ht stay
  have hL : Legit n (palette col) R Ξ := by
    by_contra hx
    exact hL ⟨ho, hx⟩
  rcases hRep with ⟨-, ⟨hSe, -⟩ | ⟨-, ht⟩⟩ | ⟨hNL, ht⟩
  · exfalso
    rcases (hSe.1 b hb _ (mg li) (h.lead_near hl)).2 with h1 | ⟨k', h1, -, h2⟩
    · exact noX' h1
    · exact noX k' h1 h2
  · exact absurd ht stay
  have own0 : 0 < row Ξ (rk (palette col) k) := by rw [ht] at t0; exact t0
  have offR : off (palette col) Ξ (((x i).1, (0 : ℝ)), k) < 0 := by unfold off; simp only; linarith
  obtain ⟨β₁, hβ₁, cl, hs⟩ := (hP.1.2.1 _ mi hi).2 offR.ne
  have hβo : Own β₁ (x i).1 := (hs.resolve_right fun h9 => absurd h9.1 (not_lt.2 offR.le)).2
  obtain rfl := hbb hβ₁ hio hβo
  have cl' : col l' = k := hL _ mi hi β₁ ⟨hβ₁, cl, .inl ⟨offR, hβo⟩⟩ _ (mg li') (h.lead_near hl')
  -- the gate
  obtain ⟨P, hPP⟩ : ∃ P, P = Paint n fc (insert (((x i).1, (0 : ℝ)), c₀) Q) := ⟨_, rfl⟩
  rw [← hPP] at hS
  have mI : (((x i).1, (0 : ℝ)), c₀) ∈ P := by
    rw [hPP]
    refine Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, ?_⟩
    have : Inner n ((((x i).1, (0 : ℝ)), c₀) : (ℝ × ℝ) × Fin m).1.1 := hu
    rw [ite_eq_left this]
  have mF : ∀ {g}, Foll n (x g).1 → g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ P := fun {g} hg hgi => by
    rw [hPP]
    refine Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hgi), ?_⟩
    have : Inner n ((lower (x i).2 x g, col g) : (ℝ × ℝ) × Fin m).1.1 := inn hg
    rw [ite_eq_left this]; rfl
  have mL : ∀ {β p}, Leads x β p → ∃ a ∈ palette col, (((x p).1, (x p).2 - (x i).2), a) ∈ P := fun {β p} hp => by
    rw [hPP]
    refine ⟨_, ?_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem fun e' => hu β hp.1 (e' ▸ hp.2)), rfl⟩⟩
    split_ifs
    · exact mem_palette col p
    · exact hfc _
  have all : ∀ q ∈ P, Foll n q.1.1 → q = (((x i).1, (0 : ℝ)), c₀) ∨
      ∃ j, j ≠ i ∧ Foll n (x j).1 ∧ q = (((x j).1, (x j).2 - (x i).2), col j) := by
    intro q hq hf
    rw [hPP] at hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · left; simp only [hu, ite_true]
    · obtain ⟨j, hj, rfl⟩ := (hQ q').1 hq'
      have hjf : Foll n (x j).1 := hf
      refine .inr ⟨j, hj, hjf, ?_⟩
      have : Inner n ((lower (x i).2 x j, col j) : (ℝ × ℝ) × Fin m).1.1 := inn hjf
      rw [ite_eq_left this]; rfl
  have lead_of : ∀ q ∈ P, ∀ β, Base n β → Wide q.1.1 β → ∃ p, Leads x β p ∧ q.1.1 = (x p).1 := by
    intro q hq β hβ hw
    rw [hPP] at hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · exact absurd hw (hu β hβ)
    · obtain ⟨j, hj, rfl⟩ := (hQ q').1 hq'
      exact ⟨j, ⟨hβ, hw⟩, rfl⟩
  have foP : ∀ q ∈ P, Foll n q.1.1 → OnCol n q.1.1 ∧ q.2 ∈ palette col := fun q hq hf => by
    rcases all q hq hf with rfl | ⟨j, -, hj, rfl⟩
    · exact ⟨h.onCol hi, hc₀⟩
    · exact ⟨h.onCol hj, mem_palette col j⟩
  -- a signal point is off the base column
  have offcol : ∀ q ∈ P, Foll n q.1.1 → ∀ β Ξ, Base n β → Own β q.1.1 → (sigOf n (palette col) β Ξ q).1 - β ≠ 0 := fun q hq hf β Ξ hβ hqo h9 => by
    obtain ⟨σ', A', D', hσ', hA', -, -, -, F'⟩ := sig_form hβ (foP q hq hf).1 hqo hf (rk_pos (foP q hq hf).2) (rk_le (palette col) q.2)
    unfold sigOf at h9
    rw [F' Ξ] at h9
    simp only at h9
    rcases hσ' with rfl | rfl <;> linarith
  have reach : ∀ {β p Ξ₀}, Leads x β p → Reach n (palette col) P β Ξ₀ ((x p).1, (x p).2 - (x i).2) → (x p).2 - (x i).2 = Ξ₀ := by
    intro β p Ξ₀ hp h1
    rcases h1 with h1 | ⟨q, hq, hqf, hqo, ⟨s, -, -, a1, a2⟩, -⟩
    · exact congrArg Prod.snd h1
    · simp only at a1 a2
      rw [hall β p hp, sub_self] at a1
      have := (mul_eq_zero.1 a1.symm).resolve_right (offcol q hq hqf β Ξ₀ hp.1 hqo)
      rw [this, zero_mul] at a2
      linarith
  obtain ⟨al, hal, mal⟩ := mL hl
  obtain ⟨-, Ξ₀, ⟨-, I2, I3⟩ | ⟨I1, I2⟩⟩ := hS
  · -- no service: two followers would be at `X`
    exfalso
    have e0 := reach hl (I3 b hb _ mal hl.2)
    have at_ : ∀ c ∈ halfOf x₀ b, Y - below col c ≤ (x c).2 → (x c).2 = X := fun c hc hlo => by
      rcases I2 _ (mF (hm hc).1 (hgi hc)) (hm hc).1 with (h1 | h1) | ⟨β, hβ, ho', -, q, hq, hw, h3⟩
      · have h1 : (x c).2 - (x i).2 = Ξ₀ := h1
        linarith
      · have h1 : (x c).2 - (x i).2 = Ξ₀ - below col c := h1
        linarith
      · exfalso
        obtain ⟨p, hp, ep⟩ := lead_of q hq β hβ hw
        have := offcol _ (mF (hm hc).1 (hgi hc)) (hm hc).1 β Ξ₀ hβ ho'
        rw [← h3, ep, hall β p hp, sub_self] at this
        exact this rfl
    have := F.low (X := X) (fun g hg => by
      have : (1 : ℝ) ≤ rk (palette col) (col g) := by exact_mod_cast rk_pos (mem_palette col g)
      unfold below; linarith) m₁ m₂ hne (at_ c₁ m₁ lo₁).ge (at_ c₂ m₂ lo₂).ge
    linarith
  -- a final phase, with the same reading
  have F₀ := fits_of h₀ h ho hb (S := P) (v := (x i).2) (Ξ := Ξ₀)
    (fun q hq hf => ⟨(I1 q hq hf).1, fun h0 => by obtain ⟨-, ⟨β, -, -, -, -, h9⟩, -⟩ := (I1 q hq hf).2 h0; exact ⟨β, h9⟩⟩)
    (fun q hq q' hq' f1 f2 o1 o2 => (((I1 q hq f1).2 o1).1 q' hq' f2 o2).symm) fun g hg => mF (hm hg).1 (hgi hg)
  obtain rfl : Ξ₀ = Ξ := by
    have a1 := F.mono F₀ h3 fun g _ => le_rfl
    have a2 := F₀.mono F h3 fun g _ => le_rfl
    linarith
  obtain ⟨rk0, -⟩ := top (Z := Ξ₀ + (x i).2) hc₀ YZ (by
    have h9 := (I1 _ mI hi).1
    unfold off row at h9
    simp only at h9
    rw [show (x i).2 - (Ξ₀ + (x i).2 - (rk (palette col) c₀ + 1 / 2)) = 0 - (Ξ₀ - (rk (palette col) c₀ + 1 / 2)) by ring]
    exact h9)
  obtain rfl : c₀ = k := rk_eq_of_mem hc₀ hk (rk0.trans rk1.symm)
  have cll : col l = c₀ := by
    rcases I2 b hb _ mal hl.2 with ⟨-, -, h1⟩ | h1 | ⟨-, -, -, q, hq, hqf, -, ⟨-, qcl, qs⟩, q4⟩ | ⟨h1, -⟩
    · exact absurd h1 (noX _ (rk_pos hal))
    · exact absurd (congrArg Prod.snd h1) noX'
    · have q0 : off (palette col) Ξ₀ q ≠ 0 := fun h9 => by rw [h9] at q4; norm_num at q4
      have qk := ((I1 _ mI hi).2 offR.ne).1 q hq hqf q0
      simp only at qk
      rcases all q hq hqf with rfl | ⟨j, hj, hjf, rfl⟩
      · rcases qs with qs | qs
        · exact absurd qs.2 hio
        · exact absurd qs.1 (not_lt.2 offR.le)
      · refine (hL _ (mg hj) hjf b ⟨hb, fun q' hq' hf' hc' => ?_, qs⟩ _ (mg li) (h.lead_near hl)).trans qk
        rcases allR q' hq' with rfl | ⟨g, hg, rfl⟩
        · exact qcl _ mI hf' hc'
        · exact qcl _ (mF hf' hg) hf' hc'
    · have := h1 _ mI hi
      unfold Right at this
      simp only at this
      linarith
  refine ⟨Ξ₀ + (x i).2, YZ, ZY, ?_, by rw [cll]; exact rk0, by rw [cl']; exact rk0⟩
  by_contra hx
  refine hNL ⟨⟨β₁, hβ₁, cl, _, mg li', hall _ _ hl', cl', fun h9 => hx ?_⟩, ?_⟩
  · unfold row at h9
    rw [rk0] at h9
    simp only at h9
    linarith
  · rintro ⟨β, hβ, q, hq, hnear, hlt, -⟩
    rcases allR q hq with rfl | ⟨p, -, rfl⟩
    · exact hi β hβ hnear
    · rcases hlead β p ⟨hβ, wide_of_near hnear⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hlt.ne cll
      · exact hlt.ne cl'

/-- **A final phase does not lift a leader that is on its base column below the reading**, if every colour is on some follower. -/
theorem lead_low (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (hT : SevenMixed.Turn col x i ρ z)
    (hH : ¬ ∃ H, SevenOver.HomeX x H) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x i a) Ξ) (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0)
    (hx : (x i).1 = b) (hv : (x i).2 ≠ Ξ) (all : ∀ c ∈ palette col, ∃ f, Foll n (x f).1 ∧ col f = c) :
    z.1 = b ∧ z.2 ≤ (x i).2 := by
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  have mF : ∀ {f}, Foll n (x f).1 → (x f, col f) ∈ seenBy col x i a := fun hf => SevenSeenInside.mem_seenBy (fne hf)
  have mL : (x i, a) ∈ seenBy col x i a := Finset.mem_image.2 ⟨i, Finset.mem_univ _, by simp⟩
  have hP := hI.2 b hl.1 _ mL hl.2
  obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := lead_go h ho hl hT hH hW hin ha hI hex
  have fin : zt.1 = b → zt.2 ≤ (x i).2 → z.1 = b ∧ z.2 ≤ (x i).2 := fun h1 h2 => by
    rw [hz]; unfold partWay; simp only
    exact ⟨by rw [hx, h1]; ring, by nlinarith⟩
  -- who is off its row calls the leader of its own colour
  have own : ∀ f, Foll n (x f).1 → SevenSeenOver.Full col x b Ξ f → col f = a := by
    intro f hf hF
    have h0 : off (palette col) Ξ (x f, col f) ≠ 0 := by
      rw [SevenSeenOver.gap_off]
      rcases hF with hF | hF <;> rw [hF.2] <;> norm_num
    obtain ⟨-, ⟨β', q, hq, hw, hqc, hβ', -, hs⟩, -⟩ := (hI.1 _ (mF hf) hf).2 h0
    have hβ : β' = b := by
      rw [SevenSeenOver.gap_off] at hs
      rcases hF with ⟨o1, hF⟩ | ⟨o1, hF⟩ <;> rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rw [hF] at s1
      · exact own_unique hβ' hl.1 (h.onCol hf) s2 o1
      · norm_num at s1
      · norm_num at s1
      · exact not_own_one hβ' hl.1 s2 o1
    subst hβ
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    obtain rfl : p = i := h.lead_one ⟨hβ', hw⟩ hl
    simpa using hqc.symm
  rcases hc with ⟨h1 | ⟨b', p, hp, -, h1⟩, -⟩ | ⟨-, hc1, ⟨f, hf, hF, hc⟩ | ⟨hno, ⟨hc, -⟩ | ⟨hc, hno'⟩⟩⟩
  · exact absurd hx h1
  · obtain ⟨f, hf, hfc⟩ := all _ (mem_palette col p)
    exact absurd hfc (h1 f hf)
  · refine fin hc1 ?_
    have hfa := own f hf hF
    have : zt.2 = row Ξ (rk (palette col) a) := by rw [hc, ← hfa]; rfl
    rw [this]
    rcases hP with ⟨-, -, h1⟩ | h1 | ⟨-, h1, -⟩ | ⟨h1, -⟩
    · exact (show (x i).2 = _ from h1).ge
    · exact absurd (congrArg Prod.snd h1) hv
    · exact h1
    · exfalso
      have h2 : gap col x Ξ f = 0 := by rw [← SevenSeenOver.gap_off]; exact sub_eq_zero.2 (h1 _ (mF hf) hf)
      rcases hF with ⟨-, h9⟩ | ⟨-, h9⟩ <;> rw [h2] at h9 <;> norm_num at h9
  · exact fin hc1 (by rw [hc])
  · exfalso
    rcases hP with ⟨-, -, h1⟩ | h1 | ⟨-, -, -, q, hq, hqf, -, hC, q4⟩ | ⟨-, h1 | ⟨h1, -⟩⟩
    · exact hno' _ (rk_pos ha) (rk_le _ _) h1
    · exact hv (congrArg Prod.snd h1)
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
      have hfi := fne hqf
      simp only [hfi, ite_false] at hC q4 hqf
      refine hno ⟨f, hqf, ?_⟩
      obtain ⟨-, -, hs⟩ := hC
      unfold SevenSeenOver.Full
      rw [SevenSeenOver.gap_off] at hs q4
      rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rw [abs_of_neg s1] at q4
        exact .inl ⟨s2, by linarith⟩
      · rw [abs_of_pos s1] at q4
        exact .inr ⟨s2, q4⟩
    · rcases h1 with h1 | ⟨q, hq, hqf, hqo, ⟨s, -, -, a1, a2⟩, -⟩
      · exact hv (congrArg Prod.snd h1)
      · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
        have hfi := fne hqf
        simp only [hfi, ite_false] at a1 a2 hqf hqo
        obtain ⟨σ', A', D', hσ', hA', -, -, -, F'⟩ := sig_form hl.1 (h.onCol hqf) hqo hqf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
        unfold sigOf at a1 a2
        rw [F' Ξ] at a1 a2
        simp only at a1 a2
        rw [hx, sub_self] at a1
        have hs : s = 0 := (mul_eq_zero.1 a1.symm).resolve_right (by rcases hσ' with rfl | rfl <;> intro h9 <;> linarith)
        rw [hs, zero_mul] at a2
        exact hv (sub_eq_zero.1 a2)
    · obtain ⟨f, hf, hfc⟩ := all a ha
      exact h1 _ (mF hf) hf hfc

end look

/-! ## The run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- `SevenLowRanks.Bad` for the half of `b` in a run: `f` obeys at the time `t` a signal of `l` under `Y`, and `l` read `X ≠ Y` at its last
*Look* before, at the time `a₀`. -/
abbrev Wrong (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (s T a₀ t : ℕ) (X Y : ℝ) (f : Fin w.1.n) : Prop :=
  Bad r (halfOf (plc r α c s) b) l (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
    (far (plc r α c s) b) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - b)
    (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - b) (fun t => (tgt r α c t l).2) T a₀ t X Y f

theorem pair_team (P : Pair r α c e b b' l l' s T) {k : ℕ} (k1 : s ≤ k) (k2 : k ≤ T) : Team (plc r α c k) w.1.col e :=
  (P.unlifted (s' := k) (T' := k) k1 k2 fun j j1 j2 => by omega).team le_rfl le_rfl

/-- **A service seen by a leader on its base column**: it is at the reading, and nobody is above. -/
theorem service_flat {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {p : Fin n} {a : Fin m} {b Ξ : ℝ}
    (h : Team x col e) (hp : Leads x b p) (hI : InService n (palette col) (seenBy col x p a) Ξ) (hx : (x p).1 = b) :
    (x p).2 = Ξ ∧ (∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ) ∧ ∀ β q, Leads x β q → (x q).2 ≤ Ξ := by
  obtain ⟨-, I2, I3⟩ := hI
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf e' => h.not_foll hp (e' ▸ hf)
  have ray : ∀ β q, Leads x β q → (x q).2 ≤ Ξ ∧ ((x q).1 = β → (x q).2 = Ξ) := by
    intro β q hq
    have mq := Finset.mem_image_of_mem (fun i => (x i, if i = p then a else col i)) (Finset.mem_univ q)
    rcases I3 β hq.1 _ mq hq.2 with h1 | ⟨j, hj, hjf, hjo, ⟨s, s0, -, a1, a2⟩, -⟩
    · have h1 : (x q).2 = Ξ := congrArg Prod.snd h1
      exact ⟨h1.le, fun _ => h1⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hj
      have hfi := fne hjf
      simp only [hfi, ite_false] at a1 a2 hjf hjo
      obtain ⟨σ', A', D', hσ', hA', hD', -, -, F'⟩ := sig_form hq.1 (h.onCol hjf) hjo hjf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
      unfold sigOf at a1 a2
      rw [F' Ξ] at a1 a2
      simp only at a1 a2
      refine ⟨by nlinarith, fun hx => ?_⟩
      rw [hx, sub_self] at a1
      have hs : s = 0 := (mul_eq_zero.1 a1.symm).resolve_right (by rcases hσ' with rfl | rfl <;> intro h9 <;> linarith)
      rw [hs, zero_mul] at a2
      exact sub_eq_zero.1 a2
  refine ⟨(ray b p hp).2 hx, fun f hf => ?_, fun β q hq => (ray β q hq).1⟩
  rcases I2 _ (SevenSeenInside.mem_seenBy (fne hf)) hf with (h1 | h1) | ⟨-, -, -, ⟨-, h1⟩, -⟩
  · exact (show (x f).2 = Ξ from h1).le
  · have h1 : (x f).2 = rowOf col Ξ f := h1
    rw [h1]
    have := rowOf_le col Ξ f
    linarith
  · exact h1.le

/-- In a final phase seen by a leader some follower is on its row. -/
theorem some_right (D : Duo r α c e b b' l l') (h8 : 8 ≤ w.1.n) {t : ℕ} {β Ξ : ℝ} {p : Fin w.1.n} {a : Fin w.1.m}
    (hp : Leads (plc r α c t) β p) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) :
    ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = 0 := by
  obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
  obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  obtain ⟨i1, k1⟩ := (hNK g).1 hg
  obtain ⟨i2, k2⟩ := (hNK g').1 hg'
  rcases SevenSeenInside.one_off D hp hI i1 i2 k1 k2 hne with h | h
  · exact ⟨g, (D.inner t i1).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
  · exact ⟨g', (D.inner t i2).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩

/-- **The wrong signal as the follower reads it**: the gate is open under the same `Y`, and no leader is far below `Y`. -/
theorem wrong_reads (B : Unlifted r α c e b b' l l' s T) {a₀ t : ℕ} {X Y : ℝ} {f : Fin w.1.n} (h0 : s ≤ a₀)
    (Bd : Wrong r α c b l s T a₀ t X Y f) : (∃ k, Reads w.1.col (plc r α c t) b Y l f k) ∧
      ∀ β p, Leads (plc r α c t) β p → Y - 2 / 3 ≤ (plc r α c t p).2 := by
  have D := B.duo
  have hn := B.n8
  have at' := Bd.lt
  have tT := Bd.tT
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ t by omega) tT.le
  have S := B.half hsT
  have hp := (signal S (by omega) tT Bd.hf Bd.lf Bd.mv).1
  obtain ⟨hff, hfo⟩ := (same_half h₀ h).1 Bd.hf
  obtain ⟨-, -, hT⟩ := D.look Bd.lf
  obtain ⟨q1, q2⟩ := B.quiet t (by omega) tT.le
  have mv : tgt r α c (t + 1) f ≠ plc r α c t f := fun h0 => Bd.mv (congrArg Prod.snd h0)
  obtain ⟨b₁, l₁, Y', k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hff hT mv
    ⟨b, l, D.lead t, fun h0 => hp (by simp only [h0, sub_self])⟩
  obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hff) hfo Rd.own
  obtain rfl := h.lead_one (D.lead t) Rd.lead
  obtain rfl := obeyed_unique Bd.O (obeyed_of h₀ h hff Rd r1 r2)
  exact ⟨⟨k, Rd⟩, leads_high h (by omega) D.even q1 q2 hff hT mv Rd⟩

/-- Every colour is on a follower, if the two leaders have the colour of a follower. -/
theorem all_colours {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {l l' g : Fin n} {b b' : ℝ}
    (hlead : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hg : Foll n (x g).1)
    (h1 : col l = col g) (h2 : col l' = col g) : ∀ c ∈ palette col, ∃ f, Foll n (x f).1 ∧ col f = c := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
  by_cases hj : Foll n (x j).1
  · exact ⟨j, hj, rfl⟩
  unfold Foll at hj
  push Not at hj
  obtain ⟨β, hβ, hw⟩ := hj
  rcases hlead β j ⟨hβ, wide_of_near hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨g, hg, h1.symm⟩
  · exact ⟨g, hg, h2.symm⟩

/-- **No low lift in the leg of a wrong signal.**  Between the last *Look* `a₀` of `l` and a wrong signal of `l` under `Y`, no follower `g` of the last
colour in the other half is lifted by a last signal from the last row under `Y` or lower. -/
theorem no_lift (P : Pair r α c e b b' l l' s T) (B : Unlifted r α c e b b' l l' s T) {s₀ s₁ a₀ t τ : ℕ} {X Y : ℝ} {f g : Fin w.1.n}
    (E₁ : r.Epoch s s₀) (E₂ : r.Epoch s₀ s₁) (h1 : s₁ ≤ a₀) (Bd : Wrong r α c b l s T a₀ t X Y f)
    (hg : g ∈ halfOf (plc r α c s) b') (gR : rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card) (t1 : a₀ ≤ τ) (t2 : τ < t)
    (L : LastSignal r α c τ g) (up : (plc r α c τ g).2 < (tgt r α c (τ + 1) g).2)
    (lo : (plc r α c τ g).2 ≤ Y - ((palette w.1.col).card + 1 / 2) + 1 / 4) : False := by
  have D := B.duo
  have hn := B.n8
  have at' := Bd.lt
  have tT := Bd.tT
  have e1 := E₁.1
  have e2 := E₂.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ τ by omega) (by omega)
  have S := B.half hsT
  have hd := S.down E₁ (by omega)
  have t1 : a₀ < τ := lt_of_le_of_ne t1 fun e' => h.not_foll (D.lead τ) (looks_same L.2.1.1 (e' ▸ Bd.lq) ▸ L.1)
  obtain ⟨XY, YX, wt, -, legs⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) Bd
  have K2 : (2 : ℝ) ≤ (palette w.1.col).card := by
    obtain ⟨i, j, hij⟩ := D.two
    exact_mod_cast Finset.one_lt_card.2 ⟨_, mem_palette w.1.col i, _, mem_palette w.1.col j, hij⟩
  have h3 := half_three h₀ D.even hn (D.lead s).1
  obtain ⟨c₁, m1, c₂, m2, hne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c s) b).erase f).card by
    have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s) b) (a := f); omega)
  rw [Finset.mem_erase] at m1 m2
  have hX : ∀ i ∈ halfOf (plc r α c s) b, i ≠ f → ∀ k, s₀ ≤ k → k ≤ a₀ → X ≤ (plc r α c k i).2 := fun i hi hif k k1 k2 => by
    have a1 := S.fall hi (show s ≤ k by omega) k2 (by omega) fun x x1 x2 => hd x (by omega) x2
    exact (wt i hi hif).1.symm.trans_le a1
  have hY : ∀ i ∈ halfOf (plc r α c s) b, i ≠ f → ∀ k, s₀ ≤ k → k ≤ t → Y - below w.1.col i ≤ (plc r α c k i).2 := fun i hi hif k k1 k2 => by
    have a1 := S.fall hi (show s ≤ k by omega) k2 (by omega) fun x x1 x2 => hd x (by omega) x2
    exact (wt i hi hif).2.symm.trans_le a1
  have sA := sigA_ne (col := w.1.col) h₀ (D.lead s).1
  -- the leader `l` is at `(b, X)`
  have hXl : (plc r α c τ l).2 = X := by
    obtain ⟨-, i, hi, σ, -, -, -, -, -, ⟨p1, p2⟩, -⟩ := legs τ t1 t2.le
    rw [L.2.2 b l (D.lead τ), sub_self] at p1
    rw [p2, (mul_eq_zero.1 p1.symm).resolve_right (sA i hi)]; ring
  obtain ⟨hgf, hgo⟩ := (same_half h₀ h).1 hg
  have hgo' : ¬ Own b (plc r α c τ g).1 := fun h9 => D.ne (own_unique (D.lead τ).1 (D.lead' τ).1 (h.onCol hgf) h9 hgo)
  obtain ⟨-, -, hT⟩ := D.look L.2.1.1
  obtain ⟨q1, q2⟩ := B.quiet τ (by omega) (by omega)
  obtain ⟨Z, YZ, ZY, zl, k1, k2⟩ := crossing h₀ h D.even q1 q2 (fun β p hp => D.third hp) (D.lead τ) (D.lead' τ) hgf hgo' hT up L.2.2 hXl XY YX h3
    m1.2 m2.2 hne (hY c₁ m1.2 m1.1 τ (by omega) t2.le) (hY c₂ m2.2 m2.1 τ (by omega) t2.le) lo
  have col1 : w.1.col l = w.1.col g := rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (k1.trans gR.symm)
  have col2 : w.1.col l' = w.1.col g := rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (k2.trans gR.symm)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Y + 1 / 2 - ((palette w.1.col).card + 1 / 2) := ⟨_, rfl⟩
  -- a low leader `l'` on its base column does not go up
  have low : ∀ j, s₀ ≤ j → j < t → r.Looks j l' → (plc r α c j l').1 = b' → (plc r α c j l').2 ≤ ζ →
      (tgt r α c (j + 1) l').1 = b' ∧ (tgt r α c (j + 1) l').2 ≤ ζ := by
    intro j j1 j2 lj hx hv
    have hj := B.team (show s ≤ j by omega) (by omega)
    obtain ⟨-, -, hTj⟩ := D.look lj
    obtain ⟨q3, q4⟩ := B.quiet j (by omega) (by omega)
    rcases P.view j (by omega) (by omega) b' l' (D.lead' j) lj with ⟨a, Ξ, hI⟩ | ⟨a, ha, Ξ, hI⟩
    · exfalso
      obtain ⟨f1, f2, f3⟩ := service_flat hj (D.lead' j) hI hx
      rcases le_or_gt j a₀ with h9 | h9
      · have a1 := hX c₁ m1.2 m1.1 j j1 h9
        have a2 := f2 c₁ ((same_half h₀ hj).1 m1.2).1
        linarith
      · obtain ⟨-, i, hi, σ, σ', s0, s1, -, -, p1, -⟩ := legs j h9 j2.le
        have a1 := (S.geo.band hi s0 s1 p1).2
        have a2 := f3 b l (D.lead j)
        linarith
    · have hex := some_right D hn (D.lead' j) hI
      have F := (final_fits h₀ hj D.even (D.lead s).1 (D.lead' j) hI (by
        obtain ⟨i, hi, hi0⟩ := hex
        refine ⟨i, hi, ?_⟩
        unfold gap at hi0
        rw [row_at] at hi0; linarith)).1
      have hYΞ : Y ≤ Ξ := by
        by_contra hx
        exact (F.2 c₁ m1.2 c₂ m2.2 hne).1 ⟨by linarith [hY c₁ m1.2 m1.1 j j1 j2.le], by linarith [hY c₂ m2.2 m2.1 j j1 j2.le]⟩
      have hgj := ((same_half h₀ hj).1 hg).1
      obtain ⟨g1, g2⟩ := lead_low hj D.even (D.lead' j) hTj q4 q3 (fun β p hp => (B.near j (by omega) (by omega) β p hp).2) ha hI hex hx
        (by intro h9; linarith) (all_colours (fun β p hp => D.third hp) hgj col1 col2)
      exact ⟨g1, g2.trans hv⟩
  -- its target is low at the time `τ`
  obtain ⟨y₀, y1, y2, y3⟩ := Sys.look_in E₂ l'
  obtain ⟨j, j1, j2, j3, j4⟩ := last_look (k := τ) ⟨y₀, y1, by omega, y3⟩
  obtain ⟨-, x2, -⟩ := D.look j3
  obtain ⟨g1, β, b0, b1, g2⟩ := glide_pt D (i := l') (show j + 1 ≤ τ from j2) fun k k1 k2 => j4 k (by omega) k2
  have hx2 : plc r α c (j + 1) l' = plc r α c j l' := by rw [x2]
  rw [hx2] at g2
  have c1 : (plc r α c τ l').1 = b' := L.2.2 b' l' (D.lead' τ)
  have g3 := congrArg Prod.fst g2
  have g4 := congrArg Prod.snd g2
  unfold partWay at g3 g4
  simp only at g3 g4
  rw [c1] at g3
  rw [zl] at g4
  have tl : (tgt r α c τ l').1 = b' ∧ (tgt r α c τ l').2 ≤ ζ := by
    rw [g1]
    by_cases hx : (plc r α c j l').1 = b'
    · by_cases hv : (plc r α c j l').2 ≤ ζ
      · exact low j j1 (by omega) j3 hx hv
      push Not at hv
      have hβ : 0 < β := lt_of_le_of_ne b0 fun h9 => by rw [← h9] at g4; linarith
      rw [hx] at g3
      have h9 : β * ((tgt r α c (j + 1) l').1 - b') = 0 := by linarith
      refine ⟨by linarith [(mul_eq_zero.1 h9).resolve_left hβ.ne'], ?_⟩
      by_contra hc
      push Not at hc
      nlinarith
    · have hj := B.team (show s ≤ j by omega) (by omega)
      have B' : Unlifted r α c e b' b l' l j (j + 1) := P.symm.unlifted (by omega) (by omega) fun k k1 k2 i _ hi => by
        obtain rfl : k = j := by omega
        exact hj.not_foll (D.lead' k) (looks_same hi.2.1.1 j3 ▸ hi.1)
      rcases SevenLowRanks.sees B' le_rfl (Nat.lt_succ_self j) j3 with ⟨Ξ, -, -, i, hi, σ, σ', s0, s1, s0', s1', ⟨p1, -⟩, ⟨p2, -⟩, -⟩ | ⟨h9, -⟩
      swap
      · exact absurd (sub_eq_zero.1 h9) hx
      have hA := sigA_ne (col := w.1.col) hj (D.lead' j).1 i hi
      have hσ : 0 < σ := lt_of_le_of_ne s0 fun h9 => hx (by rw [← h9, zero_mul] at p1; exact sub_eq_zero.1 p1)
      have h9 : (σ + β * (σ' - σ)) * sigA w.1.col (plc r α c j) b' i = 0 := by linear_combination (β - 1) * p1 - β * p2 - g3
      have h9 := (mul_eq_zero.1 h9).resolve_right hA
      have hβ : β = 1 := by
        by_contra hc
        have : β < 1 := lt_of_le_of_ne b1 hc
        nlinarith [mul_pos (sub_pos.2 this) hσ, mul_nonneg b0 s0']
      subst hβ
      exact ⟨by linarith, by linarith⟩
  -- so the leader `l'` stays low until the wrong signal
  have stay : ∀ k, τ ≤ k → k ≤ t → ((plc r α c k l').1 = b' ∧ (plc r α c k l').2 ≤ ζ) ∧ (tgt r α c k l').1 = b' ∧ (tgt r α c k l').2 ≤ ζ := by
    refine Sys.run ⟨⟨c1, by linarith⟩, tl⟩ fun k k1 k2 ⟨⟨i1, i2⟩, i3, i4⟩ => ?_
    rcases D.one k l' with ⟨γ, c0, c1, x1, x2⟩ | ⟨lk, -, x2, -⟩
    · rw [x1, x2]
      unfold partWay
      simp only
      exact ⟨⟨by rw [i1, i3]; ring, by nlinarith⟩, i3, i4⟩
    · rw [x2]
      exact ⟨⟨i1, i2⟩, low k (by omega) k2 lk i1 i2⟩
  have a1 := (wrong_reads B (by omega) Bd).2 b' l' (D.lead' t)
  have a2 := (stay t t2.le le_rfl).1.2
  linarith

/-! ### One follower of the other half -/

/-- One event of a follower `g` of the other half: it moves towards its target, or it gets a target that is not higher than its place, or a last
signal gives it a higher one. -/
theorem event (P : Pair r α c e b b' l l' s T) {τ : ℕ} (t1 : s ≤ τ) (t2 : τ < T) {g : Fin w.1.n} (hg : g ∈ halfOf (plc r α c s) b') :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (τ + 1) g).2 = (plc r α c τ g).2 + β * ((tgt r α c τ g).2 - (plc r α c τ g).2) ∧
      (tgt r α c (τ + 1) g).2 = (tgt r α c τ g).2) ∨
    ((plc r α c (τ + 1) g).2 = (plc r α c τ g).2 ∧ (tgt r α c (τ + 1) g).2 ≤ (plc r α c τ g).2) ∨
    ((plc r α c (τ + 1) g).2 = (plc r α c τ g).2 ∧ (plc r α c τ g).2 < (tgt r α c (τ + 1) g).2 ∧ LastSignal r α c τ g ∧
      ∃ Z, ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ |(plc r α c τ g).2 - (Z - (k + 1 / 2))| ≤ 1 / 4 ∧
        (tgt r α c (τ + 1) g).2 ≤ Z - (k + 1 / 2) + 1 / 4 ∧
        Fits (halfOf (plc r α c s) b) (below w.1.col) (fun i => (plc r α c τ i).2) Z) := by
  have h₀ := pair_team P le_rfl (t1.trans t2.le)
  have h := pair_team P t1 t2.le
  obtain ⟨g1, g2⟩ := (same_half h₀ h).1 hg
  exact rise P t1 t2 g1 fun h9 => P.duo.ne (own_unique (P.duo.lead τ).1 (P.duo.lead' τ).1 (h.onCol g1) h9 g2)

/-- A follower at `V` or lower stays there, if every last signal that lifts it from there keeps it there. -/
theorem keep_low (P : Pair r α c e b b' l l' s T) {g : Fin w.1.n} (hg : g ∈ halfOf (plc r α c s) b') {u k : ℕ} {V : ℝ} (su : s ≤ u) (kT : k ≤ T)
    (h1 : (plc r α c u g).2 ≤ V) (h2 : (tgt r α c u g).2 ≤ V)
    (hn : ∀ τ, u ≤ τ → τ < k → LastSignal r α c τ g → (plc r α c τ g).2 < (tgt r α c (τ + 1) g).2 → (plc r α c τ g).2 ≤ V →
      (tgt r α c (τ + 1) g).2 ≤ V) : ∀ τ, u ≤ τ → τ ≤ k → (plc r α c τ g).2 ≤ V ∧ (tgt r α c τ g).2 ≤ V := by
  refine Sys.run ⟨h1, h2⟩ fun τ t1 t2 ⟨i1, i2⟩ => ?_
  rcases event P (τ := τ) (by omega) (by omega) hg with ⟨β, b0, b1, x1, x2⟩ | ⟨x1, x2⟩ | ⟨x1, x2, L, -⟩
  · exact ⟨by rw [x1]; nlinarith, by rw [x2]; exact i2⟩
  · exact ⟨by rw [x1]; exact i1, x2.trans i1⟩
  · exact ⟨by rw [x1]; exact i1, hn τ t1 t2 L x2 i1⟩

/-- A follower with a target that is not above its place only falls while no last signal lifts it. -/
theorem keep_down (P : Pair r α c e b b' l l' s T) {g : Fin w.1.n} (hg : g ∈ halfOf (plc r α c s) b') {u k : ℕ} (su : s ≤ u) (kT : k ≤ T)
    (h1 : (tgt r α c u g).2 ≤ (plc r α c u g).2)
    (hn : ∀ τ, u ≤ τ → τ < k → LastSignal r α c τ g → (tgt r α c (τ + 1) g).2 ≤ (plc r α c τ g).2) :
    ∀ τ, u ≤ τ → τ ≤ k → (tgt r α c τ g).2 ≤ (plc r α c τ g).2 ∧ (plc r α c τ g).2 ≤ (plc r α c u g).2 := by
  refine Sys.run ⟨h1, le_rfl⟩ fun τ t1 t2 ⟨i1, i2⟩ => ?_
  rcases event P (τ := τ) (by omega) (by omega) hg with ⟨β, b0, b1, x1, x2⟩ | ⟨x1, x2⟩ | ⟨x1, x2, L, -⟩
  · rw [x1, x2]; exact ⟨by nlinarith, by nlinarith⟩
  · rw [x1]; exact ⟨x2, i2⟩
  · exact absurd (hn τ t1 t2 L) (not_le.2 x2)

/-- A follower that is lower than before, without a lift in between, has no target above its place. -/
theorem fallen (P : Pair r α c e b b' l l' s T) {g : Fin w.1.n} (hg : g ∈ halfOf (plc r α c s) b') {u k : ℕ} (su : s ≤ u) (uk : u ≤ k) (kT : k ≤ T)
    (h1 : (plc r α c k g).2 < (plc r α c u g).2)
    (hn : ∀ τ, u ≤ τ → τ < k → LastSignal r α c τ g → (tgt r α c (τ + 1) g).2 ≤ (plc r α c τ g).2) :
    (tgt r α c k g).2 ≤ (plc r α c k g).2 := by
  have key : ∀ τ, u ≤ τ → τ ≤ k → ((plc r α c u g).2 ≤ (plc r α c τ g).2 ∧ (plc r α c u g).2 ≤ (tgt r α c τ g).2) ∨
      (tgt r α c τ g).2 ≤ (plc r α c τ g).2 := by
    refine Sys.run ((le_total _ _).imp (fun h => ⟨le_rfl, h⟩) id) fun τ t1 t2 hP => ?_
    rcases event P (τ := τ) (by omega) (by omega) hg with ⟨β, b0, b1, x1, x2⟩ | ⟨x1, x2⟩ | ⟨x1, x2, L, -⟩
    · rw [x1, x2]
      exact hP.imp (fun ⟨i1, i2⟩ => ⟨by nlinarith, i2⟩) fun i1 => by nlinarith
    · rw [x1]; exact .inr x2
    · exact absurd (hn τ t1 t2 L) (not_le.2 x2)
  exact (key k uk le_rfl).resolve_left fun h => absurd h.1 (not_le.2 h1)

/-- **Why a follower has a target above its place**: its last *Look*, at a time `j` one epoch back at most, was a last signal that lifted it. -/
theorem since_look (P : Pair r α c e b b' l l' s T) {g : Fin w.1.n} (hg : g ∈ halfOf (plc r α c s) b') {s₀ s₁ k : ℕ} (hs : s ≤ s₀)
    (E : r.Epoch s₀ s₁) (h1 : s₁ ≤ k) (kT : k ≤ T) : (tgt r α c k g).2 ≤ (plc r α c k g).2 ∨
      ∃ j, s₀ ≤ j ∧ j < k ∧ LastSignal r α c j g ∧ (plc r α c j g).2 < (tgt r α c (j + 1) g).2 ∧ (plc r α c j g).2 ≤ (plc r α c k g).2 ∧
        (tgt r α c k g).2 = (tgt r α c (j + 1) g).2 ∧ ∀ i, j < i → i < k → (plc r α c i g).2 ≤ (plc r α c k g).2 := by
  have D := P.duo
  obtain ⟨y₀, y1, y2, y3⟩ := Sys.look_in E g
  obtain ⟨j, j1, j2, j3, j4⟩ := last_look (k := k) ⟨y₀, y1, by omega, y3⟩
  obtain ⟨x0, x2, -⟩ := D.look j3
  have mix : ∀ i i', j < i → i ≤ i' → i' ≤ k → (tgt r α c i' g).2 = (tgt r α c i g).2 ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
      (plc r α c i' g).2 = (plc r α c i g).2 + β * ((tgt r α c i g).2 - (plc r α c i g).2) := fun i i' i1 i2 i3 => by
    obtain ⟨g1, β, b0, b1, g2⟩ := glide_pt D (i := g) i2 fun k k1 k2 => j4 k (by omega) (by omega)
    exact ⟨congrArg Prod.snd g1, β, b0, b1, by rw [g2]; rfl⟩
  have hx2 : plc r α c (j + 1) g = plc r α c j g := by rw [x2]
  obtain ⟨g1, β, b0, b1, g2⟩ := mix (j + 1) k (by omega) j2 le_rfl
  rw [hx2] at g2
  by_cases hup : (tgt r α c (j + 1) g).2 ≤ (plc r α c j g).2
  · left; rw [g1, g2]; nlinarith
  push Not at hup
  right
  refine ⟨j, j1, j2, ?_, hup, by rw [g2]; nlinarith, g1, fun i i1 i2 => ?_⟩
  · rcases event P (τ := j) (by omega) (by omega) hg with ⟨-, -, -, -, x3⟩ | ⟨-, x3⟩ | ⟨-, -, L, -⟩
    · rw [x3, x0] at hup; exact absurd hup (lt_irrefl _)
    · exact absurd hup (not_lt.2 x3)
    · exact L
  · obtain ⟨g3, β', b0', b1', g4⟩ := mix (j + 1) i (by omega) i1 i2.le
    obtain ⟨-, β'', b0'', b1'', g5⟩ := mix i k i1 i2.le le_rfl
    rw [hx2] at g4
    have : (plc r α c i g).2 ≤ (tgt r α c i g).2 := by rw [g3, g4]; nlinarith
    rw [g5]; nlinarith

/-- **Numbers of a reading**: two followers of a half at `X` that fit `Z` give `Z = X + i + 1/2` with a whole number `i ≥ 1`. -/
theorem half_whole {n m : ℕ} {col : Fin n → Fin m} {H : Finset (Fin n)} {y : Fin n → ℝ} {Z X : ℝ} (F : Fits H (below col) y Z) {c₁ c₂ : Fin n}
    (m₁ : c₁ ∈ H) (m₂ : c₂ ∈ H) (hne : c₁ ≠ c₂) (h1 : y c₁ = X) (h2 : y c₂ = X) : ∃ i : ℤ, Z = X + i + 1 / 2 := by
  have a1 := abs_le.1 (F.1 c₁ m₁)
  have a2 := abs_le.1 (F.1 c₂ m₂)
  have a3 := F.2 c₁ m₁ c₂ m₂ hne
  unfold below at a1 a2 a3
  rw [h1] at a1 a3
  rw [h2] at a2 a3
  by_cases h3 : X = Z - (rk (palette col) (col c₁) + 1 / 2)
  · exact ⟨rk (palette col) (col c₁), by push_cast; linarith⟩
  have h4 : rk (palette col) (col c₁) = rk (palette col) (col c₂) := by
    have b1 : (rk (palette col) (col c₁) : ℝ) < rk (palette col) (col c₂) + 1 := by linarith [a1.1, a1.2, a2.1, a2.2]
    have b2 : (rk (palette col) (col c₂) : ℝ) < rk (palette col) (col c₁) + 1 := by linarith [a1.1, a1.2, a2.1, a2.2]
    have b1 : rk (palette col) (col c₁) < rk (palette col) (col c₂) + 1 := by exact_mod_cast b1
    have b2 : rk (palette col) (col c₂) < rk (palette col) (col c₁) + 1 := by exact_mod_cast b2
    omega
  rw [← h4] at a3
  rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact absurd ⟨h3, h3⟩ a3.2
  · exact absurd ⟨h3, h3⟩ a3.1

/-- What a leader off its base column reads, for both halves; and no leader is above the reading. -/
theorem sees_off (P : Pair r α c e b b' l l' s T) {k : ℕ} (k1 : s ≤ k) (k2 : k < T) (lk : r.Looks k l') (hx : (plc r α c k l').1 ≠ b') :
    ∃ Ξ, (∀ g ∈ halfOf (plc r α c s) b, Seen1 (sigA w.1.col (plc r α c s) b g) (sigD w.1.col (plc r α c s) b g)
        (below w.1.col g) Ξ (plc r α c k g).2 ((plc r α c k l).1 - b) (plc r α c k l).2) ∧
      View (halfOf (plc r α c s) b') (sigA w.1.col (plc r α c s) b') (sigD w.1.col (plc r α c s) b') (below w.1.col)
        (far (plc r α c s) b') (fun g => (plc r α c k g).2) Ξ ((plc r α c k l').1 - b') (plc r α c k l').2
        ((tgt r α c (k + 1) l').1 - b') (tgt r α c (k + 1) l').2 ∧ (plc r α c k l).2 ≤ Ξ := by
  have D := P.duo
  have h₀ := pair_team P le_rfl (k1.trans k2.le)
  have h := pair_team P k1 k2.le
  obtain ⟨-, -, hT⟩ := D.look lk
  obtain ⟨q1, q2⟩ := P.quiet k k1 k2.le
  have fne : ∀ {f}, Foll w.1.n (plc r α c k f).1 → f ≠ l' := fun hf e' => h.not_foll (D.lead' k) (e' ▸ hf)
  by_cases hF : SeesFinal r α c k l'
  · obtain ⟨a, ha, Ξ, hI⟩ := hF
    refine ⟨Ξ, fun g hg => .inr (.inl ?_), SevenLateSignals.final_view h₀ h D.even (D.lead' k) hT q2 q1 (fun β p hp => (P.near k k1 k2.le β p hp).2) ha hI hx,
      SevenLowRanks.lead_le h (D.lead k) (D.lead' k) hI⟩
    have := (SevenSeenOver.off_ray hI (fun f hf => fne hf) (D.lead' k) hx).1 g ((same_half h₀ h).1 hg).1
    unfold gap at this
    rw [row_at] at this; linarith
  · obtain ⟨a, Ξ, hI⟩ := (P.view k k1 k2 b' l' (D.lead' k) lk).resolve_right hF
    obtain ⟨S, O⟩ := lead_look h (D.lead' k) hT hI hF
    have V := view_of h₀ h (D.lead' k) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    obtain ⟨S', O'⟩ := serve_of h (D.lead' k) hI
    refine ⟨Ξ, (view_of h₀ h (D.lead k) S' O' fun _ _ => rfl).1, V, ?_⟩
    obtain ⟨-, i, hi, σ, -, s0, s1, -, -, e1, -⟩ := view_of h₀ h (D.lead k) S' O' fun _ _ => rfl
    exact ((geo_of h₀ D.even (by have := P.n8; omega) (D.lead s).1).band hi s0 s1 e1).1

/-- What a leader reads that does not just stay on its base column, for both halves. -/
theorem sees_from (P : Pair r α c e b b' l l' s T) {k : ℕ} (k1 : s ≤ k) (k2 : k < T) (lk : r.Looks k l')
    (hx : ¬ ((plc r α c k l').1 = b' ∧ (tgt r α c (k + 1) l').1 = b')) :
    ∃ Ξ, (∀ g ∈ halfOf (plc r α c s) b, Seen1 (sigA w.1.col (plc r α c s) b g) (sigD w.1.col (plc r α c s) b g)
        (below w.1.col g) Ξ (plc r α c k g).2 ((plc r α c k l).1 - b) (plc r α c k l).2) ∧
      View (halfOf (plc r α c s) b') (sigA w.1.col (plc r α c s) b') (sigD w.1.col (plc r α c s) b') (below w.1.col)
        (far (plc r α c s) b') (fun g => (plc r α c k g).2) Ξ ((plc r α c k l').1 - b') (plc r α c k l').2
        ((tgt r α c (k + 1) l').1 - b') (tgt r α c (k + 1) l').2 := by
  by_cases h9 : (plc r α c k l').1 = b'
  swap
  · obtain ⟨Ξ, a1, a2, -⟩ := sees_off P k1 k2 lk h9
    exact ⟨Ξ, a1, a2⟩
  have D := P.duo
  have h₀ := pair_team P le_rfl (k1.trans k2.le)
  have h := pair_team P k1 k2.le
  obtain ⟨-, -, hT⟩ := D.look lk
  by_cases hF : SeesFinal r α c k l'
  · exfalso
    obtain ⟨a, ha, Ξ, hI⟩ := hF
    obtain ⟨q1, q2⟩ := P.quiet k k1 k2.le
    obtain ⟨zt, β, -, -, hz, -, hc⟩ := lead_go h D.even (D.lead' k) hT q2 q1 (fun β p hp => (P.near k k1 k2.le β p hp).2) ha hI
      (some_right D P.n8 (D.lead' k) hI)
    have h8 : zt.1 = b' := by
      rcases hc with ⟨-, hc⟩ | ⟨-, hc, -⟩
      · rw [hc]
      · exact hc
    exact hx ⟨h9, by rw [hz]; unfold partWay; simp only; rw [h9, h8]; ring⟩
  · obtain ⟨a, Ξ, hI⟩ := (P.view k k1 k2 b' l' (D.lead' k) lk).resolve_right hF
    obtain ⟨S, O⟩ := lead_look h (D.lead' k) hT hI hF
    have V := view_of h₀ h (D.lead' k) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    obtain ⟨S', O'⟩ := serve_of h (D.lead' k) hI
    exact ⟨Ξ, (view_of h₀ h (D.lead k) S' O' fun _ _ => rfl).1, V⟩

/-- **At the last *Look* `a₀` of `l` before a wrong signal the followers of the last colour in the other half wait on `X`**, whatever last signals there are
in the other half.  This is `SevenCrossRanks.far_waits` for the last colour, without its hypothesis on crossings. -/
theorem last_waits (P : Pair r α c e b b' l l' s T) (B : Unlifted r α c e b b' l l' s T) {s₀ s₁ s₂ a₀ t : ℕ} {X Y : ℝ} {f g : Fin w.1.n}
    (E₁ : r.Epoch s s₀) (E₂ : r.Epoch s₀ s₁) (E₃ : r.Epoch s₁ s₂) (h1 : s₂ ≤ a₀) (Bd : Wrong r α c b l s T a₀ t X Y f)
    (hg : g ∈ halfOf (plc r α c s) b') (gR : rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card) : (plc r α c a₀ g).2 = X := by
  have D := B.duo
  have hn := B.n8
  have at' := Bd.lt
  have tT := Bd.tT
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ t by omega) tT.le
  have S := B.half hsT
  have hd := S.down E₁ (by omega)
  obtain ⟨XY, YX, wt, -, legs⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) Bd
  have G' := geo_of (col := w.1.col) h₀ D.even (by omega) (D.lead' s).1
  have h3 := half_three h₀ D.even hn (D.lead s).1
  obtain ⟨c₁, m1, c₂, m2, hne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c s) b).erase f).card by
    have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s) b) (a := f); omega)
  rw [Finset.mem_erase] at m1 m2
  have hX : ∀ i ∈ halfOf (plc r α c s) b, i ≠ f → ∀ k, s₀ ≤ k → k ≤ a₀ → X ≤ (plc r α c k i).2 := fun i hi hif k k1 k2 => by
    have a1 := S.fall hi (show s ≤ k by omega) k2 (by omega) fun x x1 x2 => hd x (by omega) x2
    exact (wt i hi hif).1.symm.trans_le a1
  have hY : ∀ i ∈ halfOf (plc r α c s) b, i ≠ f → ∀ k, s₀ ≤ k → k ≤ t → Y - below w.1.col i ≤ (plc r α c k i).2 := fun i hi hif k k1 k2 => by
    have a1 := S.fall hi (show s ≤ k by omega) k2 (by omega) fun x x1 x2 => hd x (by omega) x2
    exact (wt i hi hif).2.symm.trans_le a1
  have sA := sigA_ne (col := w.1.col) h₀ (D.lead s).1
  have sA' := sigA_ne (col := w.1.col) h₀ (D.lead' s).1
  have ρR : below w.1.col g = (palette w.1.col).card + 1 / 2 := by unfold below; rw [gR]
  obtain ⟨⟨kr, Rd⟩, -⟩ := wrong_reads B (by omega) Bd
  -- at the wrong signal nobody in the other half is below its row under `Y`
  have hlow : ∀ i ∈ halfOf (plc r α c s) b', Y - below w.1.col i ≤ (plc r α c t i).2 := fun i hi => by
    obtain ⟨hif, hio⟩ := (same_half h₀ h).1 hi
    have hne : i ≠ f := by
      rintro rfl
      exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (h.onCol hif) ((same_half h₀ h).1 Bd.hf).2 hio)
    have hb : 0 ≤ below w.1.col i := by unfold below; positivity
    rcases Rd.other i hif hne with (h3 | h3) | ⟨h3, -⟩
    · linarith
    · exact h3.ge
    · exact h3.le
  have pt : (plc r α c t l).1 ≠ b := fun h9 => (signal S (by omega) tT Bd.hf Bd.lf Bd.mv).1 (by simp only [h9, sub_self])
  -- a lift from the last row under `X` does not occur
  have nolift : ∀ τ, s₀ ≤ τ → τ < t → LastSignal r α c τ g → (plc r α c τ g).2 < (tgt r α c (τ + 1) g).2 →
      X - below w.1.col g < (plc r α c τ g).2 := fun τ t1 t2 L up => by
    by_contra hx
    push Not at hx
    rcases lt_or_ge τ a₀ with h9 | h9
    · rcases event P (τ := τ) (by omega) (by omega) hg with ⟨-, -, -, -, x3⟩ | ⟨-, x3⟩ | ⟨-, -, -, Z, k, k1, k2, x3, -, F⟩
      · rw [x3, (D.look L.2.1.1).1] at up; exact lt_irrefl _ up
      · exact absurd up (not_lt.2 x3)
      · have := F.low (X := X) (fun i hi => S.geo.row i hi) m1.2 m2.2 hne (hX c₁ m1.2 m1.1 τ t1 h9.le) (hX c₂ m2.2 m2.1 τ t1 h9.le)
        have x3 := abs_le.1 x3
        have : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
        linarith [x3.1]
    · exact no_lift P B E₁ E₂ (by omega) Bd hg gR h9 t2 L up (by linarith)
  -- so `g` is never on that row
  have above : ∀ k, s₁ ≤ k → k ≤ t → X - below w.1.col g < (plc r α c k g).2 := fun k k1 k2 => by
    by_contra hx
    push Not at hx
    have hx' : (tgt r α c k g).2 ≤ X - below w.1.col g := by
      rcases since_look P hg e1 E₂ k1 (by omega) with h9 | ⟨j, j1, j2, L, up, h9, -⟩
      · exact h9.trans hx
      · exact absurd (nolift j j1 (by omega) L up) (not_lt.2 (h9.trans hx))
    have := (keep_low P hg (by omega) tT.le hx hx' (fun τ t1 t2 L up h9 => absurd (nolift τ (by omega) t2 L up) (not_lt.2 h9)) t k2 le_rfl).1
    linarith [hlow g hg]
  obtain ⟨Ξ, sG, V⟩ := (SevenLowRanks.sees B (show s ≤ a₀ by omega) (by omega) Bd.lq).resolve_right fun h0 =>
    pt (sub_eq_zero.1 (S.home (by omega) at' tT.le Bd.lq h0.1 h0.2.1 Bd.no))
  obtain rfl := view_unique S.geo V Bd.V
  rcases sG g hg with h9 | h9 | ⟨-, -, hon⟩
  · exact h9
  · exact absurd (above a₀ (by omega) at'.le) (by rw [h9]; exact lt_irrefl _)
  exfalso
  -- `g` is on its way down, and `l'` is at its signal point; the last *Look* of `l'` before
  have offa : (plc r α c a₀ l').1 ≠ b' := fun h9 => by
    have := hon.1
    rw [h9, sub_self, one_mul] at this
    exact sA' g hg this.symm
  obtain ⟨y₀, y1, y2, y3⟩ := Sys.look_in E₃ l'
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look (k := a₀) ⟨y₀, y1, by omega, y3⟩
  have hu := B.team (show s ≤ u by omega) (by omega)
  obtain ⟨-, x2, -⟩ := D.look u3
  obtain ⟨g1, β, b0, b1, g2⟩ := glide_pt D (i := l') (show u + 1 ≤ a₀ from u2) fun k k1 k2 => u4 k (by omega) k2
  rw [show plc r α c (u + 1) l' = plc r α c u l' by rw [x2]] at g2
  have g3 := congrArg Prod.fst g2
  have g4 := congrArg Prod.snd g2
  unfold partWay at g3 g4
  simp only at g3 g4
  -- what `l'` read at the time `u`
  obtain ⟨X₁, sH, V₁⟩ := sees_from P (show s ≤ u by omega) (by omega) u3 (by
    rintro ⟨h5, h6⟩
    rw [h5, h6] at g3
    exact offa (by rw [g3]; ring))
  have X1 : X ≤ X₁ := by
    have := (sH c₁ m1.2).le (S.geo.row c₁ m1.2)
    exact (hX c₁ m1.2 m1.1 u (by omega) u2.le).trans this
  obtain ⟨-, g₀, hg₀, σ, σ', s0, s1, s0', s1', o1, o2, -, w2, w3⟩ := V₁
  have o3 : On (sigA w.1.col (plc r α c s) b' g₀) (sigD w.1.col (plc r α c s) b' g₀) X₁ (σ + β * (σ' - σ)) ((plc r α c a₀ l').1 - b')
      (plc r α c a₀ l').2 := by
    obtain ⟨p1, p2⟩ := o1
    obtain ⟨p3, p4⟩ := o2
    exact ⟨by linear_combination g3 + (1 - β) * p1 + β * p3, by linear_combination g4 + (1 - β) * p2 + β * p4⟩
  have r0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 s0', mul_nonneg (sub_nonneg.2 b1) s0]
  have r1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left s1' b0, mul_le_mul_of_nonneg_left s1 (sub_nonneg.2 b1)]
  obtain ⟨d1, -, d3⟩ := G'.circle hg₀ r0 r1 o3 (G'.pos g hg) (G'.norm g hg) (by rw [hon.1, one_mul]) (by rw [hon.2, one_mul])
  obtain rfl : X = X₁ := le_antisymm X1 d1
  obtain ⟨d4, d5, d6⟩ := d3 rfl
  obtain rfl := G'.inj g₀ hg₀ g hg d5 d6
  have hup : σ' = 1 := by
    by_contra hx
    have hx : σ' < 1 := lt_of_le_of_ne s1' hx
    have hσ : σ = 1 := by
      by_contra hc
      have hc : σ < 1 := lt_of_le_of_ne s1 hc
      rcases b1.eq_or_lt with rfl | b1
      · linarith
      · nlinarith
    exact absurd (w2 (by rw [hσ]; exact hx)) (above u u1 (by omega)).ne'
  subst hup
  have held0 : On (sigA w.1.col (plc r α c s) b' g₀) (sigD w.1.col (plc r α c s) b' g₀) X 1 ((tgt r α c a₀ l').1 - b') (tgt r α c a₀ l').2 := by
    rw [g1]; exact o2
  have closer := w3 (.inr one_pos)
  -- `l'` stays at this signal point, or some closer follower is left behind
  have key : ∀ k, a₀ ≤ k → k ≤ t → On (sigA w.1.col (plc r α c s) b' g₀) (sigD w.1.col (plc r α c s) b' g₀) X 1 ((plc r α c k l').1 - b') (plc r α c k l').2 ∧
      On (sigA w.1.col (plc r α c s) b' g₀) (sigD w.1.col (plc r α c s) b' g₀) X 1 ((tgt r α c k l').1 - b') (tgt r α c k l').2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro k1 k2
    rcases k1.eq_or_lt with rfl | k1
    · exact ⟨hon, held0⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨i1, i2⟩ := ih k (Nat.lt_succ_self k) (by omega) (by omega)
    rcases D.one k l' with ⟨γ, -, -, z1, z2⟩ | ⟨lk, -, z2, -⟩
    · rw [z1, z2]
      refine ⟨?_, i2⟩
      unfold partWay On at *
      simp only
      exact ⟨by linear_combination (1 - γ) * i1.1 + γ * i2.1, by linear_combination (1 - γ) * i1.2 + γ * i2.2⟩
    rw [z2]
    refine ⟨i1, ?_⟩
    have offk : ∀ j, a₀ ≤ j → j ≤ k → (plc r α c j l').1 ≠ b' := fun j j1 j2 h9 => by
      have := (ih j (by omega) j1 (by omega)).1.1
      rw [h9, sub_self, one_mul] at this
      exact sA' g₀ hg this.symm
    obtain ⟨X₂, sK, ⟨V1, g₁, hg₁, τ, τ', q0, q1, q0', q1', v1, v2, -, v4, v5⟩, hl⟩ := sees_off P (show s ≤ k by omega) (by omega) lk (offk k (by omega) le_rfl)
    obtain ⟨d1, d2, d3⟩ := G'.circle hg₁ q0 q1 v1 (G'.pos g₀ hg) (G'.norm g₀ hg) (by rw [i1.1, one_mul]) (by rw [i1.2, one_mul])
    rcases d1.eq_or_lt with rfl | hlt
    · obtain ⟨rfl, d5, d6⟩ := d3 rfl
      obtain rfl := G'.inj g₁ hg₁ g₀ hg d5 d6
      rcases q1'.eq_or_lt with rfl | hx
      · exact v2
      · exact absurd (v4 hx) (above k (by omega) (by omega)).ne'
    exfalso
    -- a lower reading `X₂`: the leader `l` has left its base column for good
    have a0k : a₀ < k := lt_of_le_of_ne (by omega) fun h9 => D.ne (by
      have := looks_same Bd.lq (h9 ▸ lk)
      exact h.lead_base (D.lead t) (this ▸ D.lead' t))
    have hlk : (plc r α c k l).1 ≠ b := fun h9 => by
      obtain ⟨-, i, hi, σ, -, -, -, -, -, ⟨p1, p2⟩, -⟩ := legs k a0k (by omega)
      rw [h9, sub_self] at p1
      rw [(mul_eq_zero.1 p1.symm).resolve_right (sA i hi)] at p2
      linarith
    have none : ∀ j, k ≤ j → j < t → ¬ LastSignal r α c j g₁ := fun j j1 j2 L => by
      have p0 : (plc r α c j l).1 = b := L.2.2 b l (D.lead j)
      obtain ⟨n1, γ, c0, c1, n2⟩ := glide_pt D (i := l) j1 fun i i1 i2 => Bd.no i (by omega) (by omega)
      obtain ⟨-, i, hi, σ, σ', s0, -, s0', -, ⟨p1, -⟩, ⟨p2, -⟩, -⟩ := legs k a0k (by omega)
      have n3 := congrArg Prod.fst n2
      unfold partWay at n3
      simp only at n3
      rw [p0] at n3
      have hσ : 0 < σ := lt_of_le_of_ne s0 fun h9 => hlk (by rw [← h9, zero_mul] at p1; exact sub_eq_zero.1 p1)
      have h9 : (σ + γ * (σ' - σ)) * sigA w.1.col (plc r α c s) b i = 0 := by linear_combination (γ - 1) * p1 - γ * p2 - n3
      have h9 := (mul_eq_zero.1 h9).resolve_right (sA i hi)
      have hγ : γ = 1 := by
        by_contra hc
        have : γ < 1 := lt_of_le_of_ne c1 hc
        nlinarith [mul_pos (sub_pos.2 this) hσ, mul_nonneg c0 s0']
      subst hγ
      exact pt (SevenCrossRanks.still D j2.le p0 (by rw [n1]; linarith) fun i i1 i2 => Bd.no i (by omega) i2).1
    have ne1 : ¬ On (sigA w.1.col (plc r α c s) b' g₁) (sigD w.1.col (plc r α c s) b' g₁) X₂ 1 ((plc r α c k l').1 - b') (plc r α c k l').2 := fun h9 =>
      hlt.ne' (G'.at_point hg₁ h9 (G'.pos g₀ hg) (G'.norm g₀ hg) (by rw [i1.1, one_mul]) (by rw [i1.2, one_mul]))
    -- `g₁` is closer than `g`, and was on its row under `X` at the time `u`
    have cl : far (plc r α c s) b' g₁ < far (plc r α c s) b' g₀ := by
      by_contra hc
      rcases (not_lt.1 hc).eq_or_lt with h9 | h9
      · obtain rfl := G'.key g₀ hg g₁ hg₁ h9
        have := i1.1.symm.trans v1.1
        have h8 : (1 - τ) * sigA w.1.col (plc r α c s) b' g₀ = 0 := by linear_combination this
        have h8 := (mul_eq_zero.1 h8).resolve_right (sA' g₀ hg)
        exact ne1 (by rw [show (1 : ℝ) = τ by linarith]; exact v1)
      · have hτ : 0 < τ := lt_of_le_of_ne q0 fun h8 => offk k (by omega) le_rfl (by
          have := v1.1
          rw [← h8, zero_mul] at this
          exact sub_eq_zero.1 this)
        have a1 := v5 (.inl hτ) g₀ hg h9
        have a2 := above k (by omega) (by omega)
        simp only at a1
        linarith
    have yu : (plc r α c u g₁).2 = X - below w.1.col g₁ := closer g₁ hg₁ cl
    have rw1 : below w.1.col g₁ = rk (palette w.1.col) (w.1.col g₁) + 1 / 2 := rfl
    have rk1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g₁) := by exact_mod_cast rk_pos (mem_palette w.1.col g₁)
    -- between `u` and `a₀` all readings of last signals are one, and they do not lift `g₁` to `X`
    have hold : (plc r α c a₀ g₁).2 ≤ X - rk (palette w.1.col) (w.1.col g₁) + 1 / 4 ∧
        (tgt r α c a₀ g₁).2 ≤ X - rk (palette w.1.col) (w.1.col g₁) + 1 / 4 := by
      refine keep_low P hg₁ (show s ≤ u by omega) (show a₀ ≤ T by omega) (by linarith) ?_ (fun j j1 j2 L up h9 => ?_) a₀ u2.le le_rfl
      · rcases since_look P hg₁ e1 E₂ u1 (by omega) with h9 | ⟨j, j1, j2, L, up, h9, h8, -⟩
        · linarith
        · rcases event P (show s ≤ j by omega) (by omega) hg₁ with ⟨-, -, -, -, x3⟩ | ⟨-, x3⟩ | ⟨-, -, -, Z, k', -, -, x3, x4, -⟩
          · rw [x3, (D.look L.2.1.1).1] at up; exact absurd up (lt_irrefl _)
          · exact absurd up (not_lt.2 x3)
          · have x3 := abs_le.1 x3
            linarith [x3.1]
      · rcases event P (show s ≤ j by omega) (by omega) hg₁ with ⟨-, -, -, -, x3⟩ | ⟨-, x3⟩ | ⟨-, -, -, Z, k', -, -, x3, x4, F⟩
        · rw [x3, (D.look L.2.1.1).1] at up; exact absurd up (lt_irrefl _)
        · exact absurd up (not_lt.2 x3)
        · have at_ : ∀ i ∈ halfOf (plc r α c s) b, i ≠ f → (plc r α c j i).2 = X := fun i hi hif => by
            have a1 := S.fall hi (show s ≤ u by omega) j1 (by omega) fun x x1 x2 => hd x (by omega) x2
            exact le_antisymm (a1.trans ((sH i hi).le (S.geo.row i hi))) (hX i hi hif j (by omega) j2.le)
          obtain ⟨i, hi⟩ := half_whole F m1.2 m2.2 hne (at_ c₁ m1.2 m1.1) (at_ c₂ m2.2 m2.1)
          have x3 := abs_le.1 x3
          have : (i : ℝ) - k' < -(rk (palette w.1.col) (w.1.col g₁) : ℝ) + 1 := by linarith [x3.1]
          have : i - k' < -(rk (palette w.1.col) (w.1.col g₁) : ℤ) + 1 := by exact_mod_cast this
          have : (i : ℝ) - k' ≤ -(rk (palette w.1.col) (w.1.col g₁) : ℝ) := by exact_mod_cast (show i - k' ≤ -(rk (palette w.1.col) (w.1.col g₁) : ℤ) by omega)
          linarith
    have quiet1 : ∀ j, a₀ ≤ j → j < t → ¬ LastSignal r α c j g₁ := fun j j1 j2 L => by
      rcases le_or_gt j k with h9 | h9
      · exact offk j j1 h9 (L.2.2 b' l' (D.lead' j))
      · exact none j h9.le j2 L
    have ya : (plc r α c a₀ g₁).2 = X - below w.1.col g₁ := by
      rcases sG g₁ hg₁ with h9 | h9 | ⟨-, -, h9⟩
      · linarith [hold.1]
      · exact h9
      · obtain ⟨-, h8⟩ := G'.ray hg₁ hg one_pos zero_le_one h9 hon
        exact absurd cl (by rw [h8]; exact lt_irrefl _)
    have yk := keep_low P hg₁ (show s ≤ a₀ by omega) tT.le hold.1 hold.2 (fun j j1 j2 L => absurd L (quiet1 j j1 j2)) k a0k.le (by omega)
    have yk' : (plc r α c k g₁).2 = X₂ - below w.1.col g₁ := by
      rcases V1 g₁ hg₁ with h9 | h9 | ⟨-, -, h9⟩
      · simp only at h9; linarith [yk.1]
      · exact h9
      · exact absurd h9 ne1
    have dn := fallen P hg₁ (show s ≤ a₀ by omega) a0k.le (by omega) (by rw [ya, yk']; linarith) fun j j1 j2 L => absurd L (quiet1 j j1 (by omega))
    have := (keep_down P hg₁ (show s ≤ k by omega) tT.le dn (fun j j1 j2 L => absurd L (quiet1 j (by omega) j2)) t (by omega) le_rfl).2
    linarith [hlow g₁ hg₁]
  obtain ⟨o1, -⟩ := key t at'.le le_rfl
  rcases Rd.leads b' l' (D.lead' t) D.ne.symm with ⟨i, hi, hio, σ, s0, s1, h8⟩ | ⟨h8, -⟩
  · have hm := (same_half (b := b') h₀ h).2 ⟨hi, hio⟩
    have h7 := on_iff.2 (show plc r α c t l' = onWay b' Y (signalFor w.1.col (plc r α c s) b' Y i) σ by
      rw [← h₀.same_signal h (mem_half.1 hm).1]; exact h8)
    have := (G'.circle hm s0 s1 h7 (G'.pos g₀ hg) (G'.norm g₀ hg) (by rw [o1.1, one_mul]) (by rw [o1.2, one_mul])).1
    linarith
  · rw [h8] at o1
    have := o1.1
    rw [sub_self, one_mul] at this
    exact sA' g₀ hg this.symm

/-- **A follower of the last colour in the other half was lifted twice between a view of `l` and a wrong signal**, by two last signals before `t`: at a
time `j` before them the leader `l` saw a final phase from its base column, and there are four colours or more. -/
def Lifted (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (s t : ℕ) : Prop :=
  4 ≤ (palette w.1.col).card ∧ ∃ j g u₁ u₂, s ≤ j ∧ j ≤ u₁ ∧ u₁ < u₂ ∧ u₂ < t ∧ r.Looks j l ∧ SeesFinal r α c j l ∧ (plc r α c j l).1 = b ∧
    rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card ∧ ¬ Own b (plc r α c u₁ g).1 ∧
    (LastSignal r α c u₁ g ∧ (plc r α c u₁ g).2 < (tgt r α c (u₁ + 1) g).2) ∧
    LastSignal r α c u₂ g ∧ (plc r α c u₂ g).2 < (tgt r α c (u₂ + 1) g).2

/-- `Lifted` is a case of `SevenCrossRanks.Twice`. -/
theorem Lifted.twice {s₁ t : ℕ} (h : Lifted r α c b l s₁ t) : SevenCrossRanks.Twice r α c b s₁ t := by
  obtain ⟨h4, j, g, u₁, u₂, a1, a2, a3, a4, -, -, -, a5, a6, a7, a8⟩ := h
  exact ⟨h4, g, a5, u₁, u₂, a1.trans a2, a3, a4, ⟨a6, a7⟩, a8⟩

/-- **What the other half has to exclude is excluded**, unless its follower of the last colour was lifted twice: `SevenCrossRanks.excluded` without
its hypothesis on crossings. -/
theorem barred (P : Pair r α c e b b' l l' s T) (B : Unlifted r α c e b b' l l' s T) {s₀ s₁ s₂ m T' : ℕ} (E₁ : r.Epoch s s₀)
    (E₂ : r.Epoch s₀ s₁) (E₃ : r.Epoch s₁ s₂) (hm : s₂ ≤ m) (hW : ¬ Lifted r α c b l s₀ T') :
    ∀ a₀ t X Y f, m ≤ a₀ → t ≤ T' → Wrong r α c b l s T a₀ t X Y f → ∀ u k X' Y' c' j g, s₂ ≤ u → Wrong r α c b l s T u k X' Y' c' →
      k ≤ j → j < a₀ → Y' ≤ X + ((palette w.1.col).card + 1 / 2) - 7 / 6 → r.Looks j l →
      (¬ ∃ Ξ, View (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
        (far (plc r α c s) b) (fun g => (plc r α c j g).2) Ξ ((plc r α c j l).1 - b) (plc r α c j l).2
        ((tgt r α c (j + 1) l).1 - b) (tgt r α c (j + 1) l).2) →
      g ∈ halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b' → g ∉ halfOf (plc r α c s) b →
      below w.1.col g = (palette w.1.col).card + 1 / 2 → False := by
  intro a₀ t X Y f ha htT Bd u k X' Y' c' j g hu Bk k2 k3 hY lj jV hgF hgH hgR
  have D := B.duo
  have hn := B.n8
  have at' := Bd.lt
  have tT := Bd.tT
  have uk := Bk.lt
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have S := B.half hsT
  have hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ halfOf (plc r α c s) b, (tgt r α c k g).2 ≤ (plc r α c k g).2 := S.down E₁ (by omega)
  have hg := (Finset.mem_union.1 hgF).resolve_left hgH
  have gR : rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card := by
    unfold below at hgR
    exact_mod_cast add_right_cancel hgR
  have K1 : (1 : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast gR ▸ rk_pos (mem_palette w.1.col g)
  have fg : ∀ {τ}, s ≤ τ → τ ≤ T → Foll w.1.n (plc r α c τ g).1 ∧ ¬ Own b (plc r α c τ g).1 := fun {τ} t1 t2 => by
    have h := B.team t1 t2
    obtain ⟨g1, g2⟩ := (same_half h₀ h).1 hg
    exact ⟨g1, fun g3 => hgH ((same_half h₀ h).2 ⟨g1, g3⟩)⟩
  have ga := last_waits P B E₁ E₂ E₃ (show s₂ ≤ a₀ by omega) Bd hg gR
  have gu := last_waits P B E₁ E₂ E₃ hu Bk hg gR
  have h3 := half_three h₀ D.even hn (D.lead s).1
  have wt := (waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) Bd).2.2.1
  obtain ⟨-, YX', wk, -⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) Bk
  obtain ⟨g₁, m1, g₂, m2, hne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c s) b).erase f).card by
    have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s) b) (a := f); omega)
  rw [Finset.mem_erase] at m1 m2
  have fall : ∀ i ∈ halfOf (plc r α c s) b, ∀ τ τ', k ≤ τ → τ ≤ τ' → τ' ≤ a₀ → (plc r α c τ' i).2 ≤ (plc r α c τ i).2 := fun i hi τ τ' t1 t2 t3 =>
    S.fall hi (by omega) t2 (by omega) fun x x1 x2 => hd x (by omega) x2
  have high : ∀ τ Z, k ≤ τ → τ ≤ a₀ → Fits (halfOf (plc r α c s) b) (below w.1.col) (fun i => (plc r α c τ i).2) Z → Z ≤ Y' := fun τ Z t1 t2 F =>
    F.high h3 fun i hi hic => (fall i hi k τ le_rfl t1 t2).trans (wk i hi hic).2.le
  -- the final phase at the time `j`
  have h := B.team (show s ≤ j by omega) (by omega)
  obtain ⟨-, -, hT⟩ := D.look lj
  have hF : SeesFinal r α c j l := by
    by_contra hF
    obtain ⟨a, Ξ, hI⟩ := (B.view j (by omega) (by omega) lj).resolve_right hF
    obtain ⟨S₁, O₁⟩ := lead_look h (D.lead j) hT hI hF
    have V := view_of h₀ h (D.lead j) S₁ O₁ fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    exact jV ⟨Ξ, V⟩
  have pj : (plc r α c j l).1 = b := by
    rcases SevenLowRanks.sees B (show s ≤ j by omega) (by omega) lj with ⟨Ξ, -, V⟩ | ⟨h9, -⟩
    · exact absurd ⟨Ξ, V⟩ jV
    · exact sub_eq_zero.1 h9
  obtain ⟨a, -, Z, hI⟩ := id hF
  obtain ⟨Fj, gj⟩ := final_fits h₀ h D.even (D.lead s).1 (D.lead j) hI (by
    obtain ⟨i, hi, hi0⟩ := some_right D hn (D.lead j) hI
    refine ⟨i, hi, ?_⟩
    unfold gap at hi0
    rw [row_at] at hi0; linarith)
  have gj := abs_le.1 (gj g (fg (show s ≤ j by omega) (by omega)).1)
  rw [hgR] at gj
  have ZY := high j Z k2 k3.le Fj
  have b1 : (plc r α c j g).2 ≤ Y' - ((palette w.1.col).card + 1 / 2) + 1 / 4 := by linarith [gj.2]
  -- its target is as low
  have b2 : (tgt r α c j g).2 ≤ Y' - ((palette w.1.col).card + 1 / 2) + 1 / 4 := by
    rcases since_look P hg e1 E₂ (show s₁ ≤ j by omega) (by omega) with h9 | ⟨i, i1, i2, L, up, h9, h8, h7⟩
    · exact h9.trans b1
    rcases lt_or_ge i k with ik | ik
    · exfalso
      rcases le_or_gt u i with ui | ui
      · exact no_lift P B E₁ E₂ (show s₁ ≤ u by omega) Bk hg gR ui ik L up (h9.trans b1)
      · have := h7 u ui (by omega)
        linarith
    · rcases event P (τ := i) (by omega) (by omega) hg with ⟨-, -, -, -, x3⟩ | ⟨-, x3⟩ | ⟨-, -, -, Z', k', -, m2, x3, x4, F⟩
      · rw [x3, (D.look L.2.1.1).1] at up; exact absurd up (lt_irrefl _)
      · exact absurd up (not_lt.2 x3)
      · have x3 := abs_le.1 x3
        have a3 := F.mono Fj h3 fun x hx => fall x hx i j ik i2.le k3.le
        have a4 := high i Z' ik (by omega) F
        have : (palette w.1.col).card ≤ k' := by
          by_contra hx
          have : (k' : ℝ) + 1 ≤ (palette w.1.col).card := by exact_mod_cast not_le.1 hx
          linarith [x3.1, gj.2]
        obtain rfl := le_antisymm m2 this
        rw [h8]; linarith
  obtain ⟨K4, u₁, u₂, u1, u2, u3, ⟨U1, r1⟩, U2, r2⟩ := climb (U := fun τ => LastSignal r α c τ g) (X := X)
    (h := fun t g => (plc r α c t g).2) (yy := fun t => (plc r α c t g).2) (xx := fun t => (tgt r α c t g).2) h3 (fun i hi => S.geo.row i hi)
    (fun i hi τ τ' t1 t2 t3 => fall i hi τ τ' (by omega) t2 t3) m1.2 m2.2 hne
    (wt g₁ m1.2 m1.1).1 (wt g₂ m2.2 m2.1).1 (fun τ Z t1 t2 F => high τ Z (by omega) t2 F) hY
    (fun τ t1 t2 => rise P (by omega) (by omega) (fg (show s ≤ τ by omega) (by omega)).1 (fg (show s ≤ τ by omega) (by omega)).2)
    k3.le b1 b2 ga
  exact hW ⟨K4, j, g, u₁, u₂, by omega, u1, u2, by omega, lj, hF, pj, gR, (fg (show s ≤ u₁ by omega) (by omega)).2, ⟨U1, r1⟩, U2, r2⟩

/-- **Every signal is right after eight epochs**, any number of colours, if no follower of its own half obeys a last signal and no follower of
the last colour in the other half is `Lifted`.  Last signals of the other half may cross signals as they like. -/
theorem right (B : Unlifted r α c e b b' l l' s T) (P : Pair r α c e b b' l l' s T) {m t : ℕ} {f : Fin w.1.n}
    (hW : ∀ s₁, r.Epoch s s₁ → ¬ Lifted r α c b l s₁ t) (hE : r.EpochsBetween 8 s m)
    (h1 : m ≤ t) (h2 : t < T) (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    RightSignal r α c b l t f := by
  have D := B.duo
  have hn := B.n8
  obtain ⟨s₁, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₂, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₃, E₃, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₄, E₄, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₅, E₅, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₆, E₆, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₇, E₇, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₈, E₈, hE, l8⟩ := Sys.split_epoch hE
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have e5 := E₅.1
  have e6 := E₆.1
  have e7 := E₇.1
  have e8 := E₈.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ t by omega) h2.le
  have S := B.half hsT
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₈ l
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look (k := t) ⟨u₀, v1, by omega, v3⟩
  obtain ⟨-, x2, hT⟩ := D.look hM.1
  obtain ⟨q1, q2⟩ := B.quiet t (by omega) h2.le
  obtain ⟨b₁, l₁, Ξ, k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hf hT hM.2 hoff
  obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hf) ho Rd.own
  obtain rfl := h.lead_one (D.lead t) Rd.lead
  have O := obeyed_of h₀ h hf Rd r1 r2
  have hm := (same_half (b := b) h₀ h).2 ⟨hf, ho⟩
  -- the target is not the place, and both are in one column
  have hcol : (tgt r α c (t + 1) f).1 = (plc r α c t f).1 := by
    have hi : Inner w.1.n (plc r α c t f).1 := fun β hb hw => h.not_foll ⟨hb, hw⟩ hf
    have hc : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]
  have mv : (tgt r α c (t + 1) f).2 ≠ (plc r α c t f).2 := fun hx => hM.2 (Prod.ext hcol hx)
  have off := (signal S (by omega) h2 hm hM.1 mv).1
  obtain ⟨X, hX, V⟩ := (B.look (show s ≤ u by omega) (show u < T by omega) u3).resolve_right fun h0 =>
    off (S.home (by omega) u2 h2.le u3 h0.1 h0.2 u4)
  obtain rfl : Ξ = X := by
    by_contra hne
    exact no_bad S (F := halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b') (sigA_ne h₀ (D.lead s).1)
      (fun k k1 k2 hk => (SevenLowRanks.sees B k1 k2 hk).imp (fun ⟨Ξ, _, V⟩ => ⟨Ξ, V⟩) id) Finset.subset_union_left
      (half_three h₀ D.even hn (D.lead s).1) e1 (show s₁ ≤ s₃ by omega) (S.down E₁ (by omega)) E₄ E₅ E₆ E₇
      (barred P B E₁ E₂ E₃ (show s₃ ≤ s₅ by omega) (hW s₁ E₁))
      u1 t f Ξ le_rfl ⟨u2, h2, u3, u4, V, hm, hM.1, mv, O, hne⟩
  have S₁ := S.sys (u := u) (T' := t) (by omega) h2.le fun j j1 j2 hj => by
    rcases j1.eq_or_lt with rfl | j1
    · exact ⟨Ξ, V⟩
    · exact absurd hj (u4 j j1 j2)
  obtain ⟨L₀, -⟩ := S₁.view_leg (Q := fun _ => True) le_rfl u2 u3 V fun _ _ _ => trivial
  obtain ⟨L, -⟩ := leg_on S₁ (by omega) u2 le_rfl (fun k k1 k2 => S.down E₁ (by omega) k (by omega) (by omega))
    (fun k k1 k2 => u4 k (by omega) k2) L₀
  obtain ⟨-, r3, -, -, r5⟩ := L.right S.geo O
  obtain ⟨o1, o2⟩ := r5.resolve_left mv
  have p1 := on_iff.1 o1
  have p2 := on_iff.1 o2
  rw [onWay_one, ← h₀.same_signal h (mem_half.1 hm).1] at p1 p2
  have hk : k = rk (palette w.1.col) (w.1.col f) := (h.way_decode (Ξ := Ξ) (D.lead t).1 hf ho hf ho zero_le_one le_rfl Rd.k1 Rd.k2 (by
    rw [onWay_one, ← p1]; exact Rd.point)).2.2
  subst hk
  refine ⟨Ξ, u, u2, u3, u4, hX, Rd, r1, fun t' t1 hn' => ?_⟩
  have stand : plc r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f ∧ tgt r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f := by
    induction t', t1 using Nat.le_induction with
    | base => exact ⟨p1, p2⟩
    | succ t' t1 ih =>
      obtain ⟨i1, i2⟩ := ih fun k k1 k2 => hn' k k1 (by omega)
      obtain ⟨β, -, -, x3, x4⟩ := (D.one t' l).resolve_right fun hx => hn' t' t1 (by omega) hx.1
      exact ⟨by rw [x3, i1, i2, SevenSeenInside.way_rest], by rw [x4, i2]⟩
  exact stand.1

/-- **After eight epochs a signal is right, or one of two things happened before it**: a last signal was obeyed in the same half; or a follower
of the last colour in the other half was `Lifted` after the first epoch, with four colours or more.  In the last case all that `SevenLowRanks.right_or_both` says in
its third case holds as well.  This is `SevenCrossRanks.right_or_twice` **without its case `Crossed`**.  Even `n ≥ 8`, two colours or
more; `Seen` and `Inside` are the hypotheses of `InsideEnds`. -/
theorem right_or_lifted (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {m t : ℕ} (hE : r.EpochsBetween 8 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      (∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) ∨
      ((∃ s₁, r.Epoch s s₁ ∧ Lifted r α c b l s₁ t) ∧
        ∃ g g', g ≠ g' ∧ Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧ Foll w.1.n (plc r α c t g').1 ∧
          Own b (plc r α c t g').1 ∧
          rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col g') < (palette w.1.col).card)) := by
  have sm := epochs_le hE
  obtain ⟨m₆, E₆, E₂⟩ := epochs_add 6 (b := 2) hE
  have k2 := epochs_le E₂
  obtain ⟨b, l, hl, hfo, h | h | ⟨-, -, h⟩⟩ := SevenLowRanks.right_or_both hδ hr hn ho h2 hF hS hI E₆ (k2.trans h1) h3 hf hM hoff
  · exact ⟨b, l, hl, hfo, .inl h⟩
  · exact ⟨b, l, hl, hfo, .inr (.inl h)⟩
  refine ⟨b, l, hl, hfo, ?_⟩
  by_cases c1 : ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g
  · exact .inr (.inl c1)
  by_cases c3 : ∃ s₁, r.Epoch s s₁ ∧ Lifted r α c b l s₁ t
  · exact .inr (.inr ⟨c3, h⟩)
  left
  obtain ⟨e, b₁, b₂, l₁, l₂, D, hN, hQ, hV⟩ := stretch hδ hr (by omega) ho h2 hF hS hI
  have sign : ∀ u, s ≤ u → u < t + 1 → ∀ g, Own b (plc r α c u g).1 → ¬ LastSignal r α c u g := fun u a1 a2 g hgo hg => by
    rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
    · obtain ⟨β, p, hp, hne⟩ := hoff
      exact hne (hg.2.2 β p hp)
    · exact c1 ⟨u, g, a1, a2, hgo, hg⟩
  have main : ∀ {b' l'}, Duo r α c e b b' l l' → RightSignal r α c b l t f := fun {b' l'} D => by
    have P : Pair r α c e b b' l l' s (t + 1) :=
      ⟨D, hn, fun u a1 a2 => hN u a1 (by omega), fun u a1 a2 => hQ u a1 (by omega), fun u a1 a2 => hV u a1 (by omega)⟩
    exact right (P.unlifted le_rfl le_rfl sign) P (fun s₁ E hx => c3 ⟨s₁, E, hx⟩) hE h1 (Nat.lt_succ_self t) hf hfo hM hoff
  rcases D.third hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact main D
  · exact main D.symm

/-- **Up to three colours a wrong signal needs a last signal of the same half**: after eight epochs a signal is right, or a last signal was
obeyed before it in the same half.  Last signals of the other half do no harm. -/
theorem right_or_same (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (h4 : (palette w.1.col).card ≤ 3) {m t : ℕ} (hE : r.EpochsBetween 8 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) := by
  obtain ⟨b, l, hl, hfo, h | h | ⟨⟨-, -, h, -⟩, -⟩⟩ := right_or_lifted hδ hr hn ho h2 hF hS hI hE h1 h3 hf hM hoff
  · exact ⟨b, l, hl, hfo, .inl h⟩
  · exact ⟨b, l, hl, hfo, .inr h⟩
  · omega

end runs

end SevenLateCrossing

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
