module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13

@[expose] public section

/-!
# The excursion round of the radius-2 handshake, stated once

The `two_radius_2` lemma files (`TwoRadius2BothCommon`, `TwoRadius2CycleACommon`,
`TwoRadius2DepartCycleA`, `TwoRadius2DepartCycleB`, `TwoRadius2Frozen`) each carry a local copy of
the excursion invariant `CycInv` and of its round lemmas `cyc_core` and `cyc_step`, with the same
proof. The proof is given here once, with the invariant written out as its defining conjunction;
each file keeps its own `CycInv` and its names `cyc_core`, `cyc_step` as one-line applications
(the local `CycInv` unfolds to the conjunction below by definition).

| Source | Lean name | Status |
|---|---|---|
| `TwoRadius2Algo` handshake (Papin2026Deterministic, Def. 4.1, p. 5), one excursion round without settling, shared proof of `cyc_core` | `cyc_core` | PROVED |
| the same round stated from the invariant, shared proof of `cyc_step` | `cyc_step` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.CycStep

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- **One excursion round without settling.** An active agent `P` whose transition in round `r`
is `signalStep` of a memory `m` in mode 3 with counter `c` (safe port `p` of the base `b` leading to
`x`, walks `wv`, `wvx`, flags `fSelf = (4 ≤ c)`, `away = (3 ≤ c % 5)`, `fOther = fo`), on `x` when
away and on `b` otherwise, with entry port the back port of `p` when away, and whose settling test
`hns` is false (with `off` the off-base observation), satisfies the excursion invariant (the body
of the local `CycInv`) in round `r + 1` with counter `c + 1` and `fOther = fo || off`. The agent
moves out at `c % 5 = 2` and back at `c % 5 = 4`; `PortsOk` gives the back port. -/
theorem cyc_core (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (m : Mem)
    (hact : Active w r P)
    (htr : tr w.bound (memAt w r P) (viewOf w r P) = signalStep w.bound m (viewOf w r P))
    (c : ℕ) (b x : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b) (hx : w.g.nbr b p = x)
    (wv wvx : List ℕ) (fo : Bool)
    (hm3 : m.mode = 3) (hc : m.cnt = c) (hmv : m.moved = false) (hsx : m.sx = some p)
    (hwv : m.wv = wv) (hwvx : m.wvx = wvx) (hfs : m.fSelf = decide (4 ≤ c))
    (haw : m.away = decide (3 ≤ c % 5)) (hfo : m.fOther = fo)
    (hpos : (st w r P).pos = if 3 ≤ c % 5 then x else b)
    (hent : 3 ≤ c % 5 → (st w r P).entry = some (w.g.back b p))
    (off : Bool)
    (hoff : (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
      else !(occAt (viewOf w r P) wv)) = off)
    (hns : ((decide (4 ≤ c) || decide (3 ≤ c % 5)) && (fo || off)) = false) :
    Active w (r + 1) P ∧ (memAt w (r + 1) P).mode = 3 ∧ (memAt w (r + 1) P).cnt = c + 1 ∧
      (memAt w (r + 1) P).moved = false ∧ (memAt w (r + 1) P).sx = some p ∧
      (memAt w (r + 1) P).wv = wv ∧ (memAt w (r + 1) P).wvx = wvx ∧
      (memAt w (r + 1) P).fSelf = decide (4 ≤ c + 1) ∧
      (memAt w (r + 1) P).away = decide (3 ≤ (c + 1) % 5) ∧
      (memAt w (r + 1) P).fOther = (fo || off) ∧
      (st w (r + 1) P).pos = (if 3 ≤ (c + 1) % 5 then x else b) ∧
      (3 ≤ (c + 1) % 5 → (st w (r + 1) P).entry = some (w.g.back b p)) := by
  have hve : (viewOf w r P).entry = (st w r P).entry := rfl
  have hent' : (st w (r + 1) P).entry =
      match (tr w.bound (memAt w r P) (viewOf w r P)).2 with
      | .move q => if q < w.g.deg (st w r P).pos then some (w.g.back (st w r P).pos q)
          else (st w r P).entry
      | _ => (st w r P).entry := by
    rw [st_succ_active w r P hact]
    cases (tr w.bound (memAt w r P) (viewOf w r P)).2 <;> rfl
  have hstop : (tr w.bound (memAt w r P) (viewOf w r P)).2 ≠ .stop → Active w (r + 1) P := by
    intro hs
    refine ⟨by have := hact.1; omega, ?_⟩
    rw [st_succ_active w r P hact]
    revert hs
    cases (tr w.bound (memAt w r P) (viewOf w r P)).2 <;> simp [applyAct]
  have hs := sig_cyc w.bound m (viewOf w r P) p hsx off (by rw [haw, hwvx, hwv]; exact hoff)
    (by rw [hfs, haw, hfo]; exact hns)
  rw [hs] at htr
  have hmem : memAt w (r + 1) P = _ := (memAt_succ_active w r P hact).trans (congrArg Prod.fst htr)
  have hpos' : (st w (r + 1) P).pos = _ :=
    (pos_succ_active w r P hact).trans (congrArg (w.g.after (st w r P).pos) (congrArg Prod.snd htr))
  rw [htr] at hent'
  have hact' : Active w (r + 1) P := hstop (by rw [htr]; split_ifs <;> simp)
  simp only [hc, hfs, haw, hfo] at hmem
  have hback := hp.1 b p hpd
  rw [hx] at hback
  refine ⟨hact', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem]; exact hm3
  · rw [hmem]
  · rw [hmem]; exact hmv
  · rw [hmem]; exact hsx
  · rw [hmem]; exact hwv
  · rw [hmem]; exact hwvx
  · rw [hmem]
    show (decide (4 ≤ c) || decide (3 ≤ c % 5)) = decide (4 ≤ c + 1)
    by_cases h1 : 4 ≤ c
    · simp [h1, show 4 ≤ c + 1 by omega]
    · have : c ≤ 3 := by omega
      interval_cases c <;> simp
  · rw [hmem]
    show (if c % 5 = 2 then true else if c % 5 = 4 then false else decide (3 ≤ c % 5)) =
      decide (3 ≤ (c + 1) % 5)
    split_ifs with h1 h2
    · simp; omega
    · simp; omega
    · have : 3 ≤ c % 5 ↔ 3 ≤ (c + 1) % 5 := by omega
      simp [this]
  · rw [hmem]
  · rw [hpos']
    simp only [hc]
    by_cases h2 : c % 5 = 2
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
      simp only [CFGraph.after, hpos, ite_eq_right (show ¬ 3 ≤ c % 5 by omega), ite_eq_left hpd, hx]
    · by_cases h4 : c % 5 = 4
      · rw [ite_eq_right h2, ite_eq_left h4, ite_eq_right (by omega)]
        simp only [CFGraph.after, hve, hent (by omega), Option.getD_some, hpos,
          ite_eq_left (show 3 ≤ c % 5 by omega)]
        rw [ite_eq_left hback.1]; exact hback.2.1
      · rw [ite_eq_right h2, ite_eq_right h4]
        simp only [CFGraph.after, hpos]
        have : 3 ≤ c % 5 ↔ 3 ≤ (c + 1) % 5 := by omega
        simp only [this]
  · intro h3
    rw [hent']
    simp only [hc]
    by_cases h2 : c % 5 = 2
    · simp [h2, hpos, hpd]
    · by_cases h4 : c % 5 = 4
      · exact absurd h3 (by omega)
      · simp only [h2, h4, ite_false]
        exact hent (by omega)

/-- **One excursion round from the invariant.** If the excursion invariant (the body of the local
`CycInv`) holds in round `r` with counter `c` and flag `fo`, and the settling test of the current
view is false (`hns`), it holds in round `r + 1` with counter `c + 1` and `fOther` updated by the
observed off-base value. It unpacks the invariant and applies `cyc_core`. -/
theorem cyc_step (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (c : ℕ)
    (b x : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b) (hx : w.g.nbr b p = x)
    (wv wvx : List ℕ) (fo : Bool)
    (h : Active w r P ∧ (memAt w r P).mode = 3 ∧ (memAt w r P).cnt = c ∧
      (memAt w r P).moved = false ∧ (memAt w r P).sx = some p ∧ (memAt w r P).wv = wv ∧
      (memAt w r P).wvx = wvx ∧ (memAt w r P).fSelf = decide (4 ≤ c) ∧
      (memAt w r P).away = decide (3 ≤ c % 5) ∧ (memAt w r P).fOther = fo ∧
      (st w r P).pos = (if 3 ≤ c % 5 then x else b) ∧
      (3 ≤ c % 5 → (st w r P).entry = some (w.g.back b p)))
    (hns : ((decide (4 ≤ c) || decide (3 ≤ c % 5)) && (fo ||
      (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
        else !(occAt (viewOf w r P) wv)))) = false) :
    let fo' := fo || (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
        else !(occAt (viewOf w r P) wv))
    Active w (r + 1) P ∧ (memAt w (r + 1) P).mode = 3 ∧ (memAt w (r + 1) P).cnt = c + 1 ∧
      (memAt w (r + 1) P).moved = false ∧ (memAt w (r + 1) P).sx = some p ∧
      (memAt w (r + 1) P).wv = wv ∧ (memAt w (r + 1) P).wvx = wvx ∧
      (memAt w (r + 1) P).fSelf = decide (4 ≤ c + 1) ∧
      (memAt w (r + 1) P).away = decide (3 ≤ (c + 1) % 5) ∧
      (memAt w (r + 1) P).fOther = fo' ∧
      (st w (r + 1) P).pos = (if 3 ≤ (c + 1) % 5 then x else b) ∧
      (3 ≤ (c + 1) % 5 → (st w (r + 1) P).entry = some (w.g.back b p)) := by
  obtain ⟨ha, h3, hc, hmv, hsx, hwv, hwvx, hfs, haw, hfo, hpos, hent⟩ := h
  exact cyc_core w hp r P (memAt w r P) ha (tr_sig w.bound _ _ h3 hmv) c b x p hpd hx wv wvx fo
    h3 hc hmv hsx hwv hwvx hfs haw hfo hpos hent _ rfl hns

end MobilityMatters.Survey.CollisionFreeExploration.CycStep
