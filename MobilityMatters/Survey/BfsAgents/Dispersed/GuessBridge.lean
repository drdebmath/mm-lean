module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: from the visit model to `GuessSpec` (subtask of hub task 3038)

Proves `GuessSpec` (LeaderDefs.lean) from `VSim` and `VGuessSpec` (GuessDefs.lean).

The rule is the simulating rule `vStep P` of the program `P` given by `VGuessSpec`; the flag and
the post are read through `vState`, and the constant is `8 C + 100`. The start record
`encGuess L B` has tag `L ≠ 0`, so `VSim` applies: in round `B = 2 (B / 2)` every agent is home
with the start record (`B = 0`) or `vEven` of its macro state, and `vState` of either is the macro
state in macro round `B / 2` (`gb_state_end`). Records up to round `B` are the start record,
`vEven s` or `vOdd s a d` with `s` a macro state of macro round `≤ B / 2` (bounded by
`VGuessSpec`), `a ≤ n` (arrival ports are below the degree of the neighbour, `≤ n`) and `d ≤ n`.

| source | Lean name | status |
|---|---|---|
| `GuessSpec` from the visit model | `guessSpec_of_visit` | PROVED (from `VSim`, `VGuessSpec`) |
| size of a paired record | `size_pair_le` | PROVED (Shared/Helpers21.lean) |
| degree at most `n` | `degree_le_n` | PROVED (Shared/Helpers21.lean) |
| arrival code at most `n` | `gb_arr_le` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Old names kept for `GuessVisitRec.lean` (outside the dedup scope of #4641); the statements live
in Shared/Helpers21.lean. -/
alias gb_size_pair_le := size_pair_le
alias gb_size_le_self := nat_size_le_self
alias gb_degree_le_n := degree_le_n

/-- A number at most `n` has at most `log₂ n + 1` bits. -/
theorem gb_size_le_log2 {x n : ℕ} (h : x ≤ n) : Nat.size x ≤ Nat.log2 n + 1 := by
  rw [Nat.size_le]; exact lt_of_le_of_lt h Nat.lt_log2_self

/-- The port an agent visits is a port of its home node. -/
theorem gb_vPort_lt (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team)
    (p : Fin w.D) (h : vPort P w s i = some p) : p.val < w.G.degree (w.start i) := by
  unfold vPort at h
  split at h
  · split_ifs at h with hc
    · injection h with h
      subst h
      exact hc.2
  · cases h

/-- The code of an arrival port is at most `n`. -/
theorem gb_arr_le (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team) :
    optCode (vArr P w s i) ≤ w.n := by
  unfold vArr
  cases hp : vPort P w s i with
  | none => show 0 ≤ w.n; omega
  | some p =>
    show (w.G.rev (w.start i) p).val + 1 ≤ w.n
    have h1 := w.G.rev_valid (w.start i) p (gb_vPort_lt P w s i p hp)
    have h2 := degree_le_n w (w.G.nbr (w.start i) p)
    omega

/-- The state of an even record. -/
theorem gb_vState_vEven (s : ℕ) : vState (vEven s) = s := by
  simp [vState, vEven, Nat.unpair_pair]

/-- The start record is read as is. -/
theorem gb_vState_enc (L B : ℕ) (hL : 0 < L) : vState (encGuess L B) = encGuess L B := by
  have hL' : L ≠ 0 := by omega
  simp [vState, encGuess, Nat.unpair_pair, hL']

/-- The arithmetic of the constant `8 C + 100`. -/
theorem gb_arith (C X y : ℕ) (h : y ≤ 8 * (C * X + C) + 100 * X + 100) :
    y ≤ (8 * C + 100) * X + (8 * C + 100) := by
  nlinarith

/-- `GuessSpec` from the exact simulation and the election in the visit model. -/
theorem guessSpec_of_visit (hS : VSim) (hV : VGuessSpec) : GuessSpec := by
  obtain ⟨P, ok, info, C, hP⟩ := hV
  refine ⟨vStep P, fun r => ok (vState r), fun r => info (vState r), 8 * C + 100, ?_⟩
  intro w hw L B hL hB
  obtain ⟨hagree, hpost, hfit, hsize⟩ := hP w hw L B hL hB
  have h0 : ∀ i : Fin w.team, ((fun _ => encGuess L B) i).unpair.1 ≠ 0 := by
    intro i
    have hL' : L ≠ 0 := by omega
    simpa [encGuess, Nat.unpair_pair] using hL'
  have hsim := hS P w (fun _ => encGuess L B) h0
  have hBK : 2 * (B / 2) = B := by omega
  have hend : ∀ i, runFrom (vStep P) w (homeConf w fun _ => encGuess L B) B i =
      (w.start i, if B / 2 = 0 then encGuess L B
        else vEven (vRun P w (fun _ => encGuess L B) (B / 2) i)) := by
    intro i
    have h := (hsim (B / 2)).1 i
    rw [hBK] at h
    exact h
  have hst : ∀ i, vState (runFrom (vStep P) w (homeConf w fun _ => encGuess L B) B i).2 =
      vRun P w (fun _ => encGuess L B) (B / 2) i := by
    intro i
    rw [hend i]
    by_cases hk : B / 2 = 0
    · simp only [hk, ↓reduceIte]
      rw [gb_vState_enc L B hL]
      rfl
    · simp only [hk, ↓reduceIte]
      exact gb_vState_vEven _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hend i]
  · intro i j
    simp only [hst]
    exact hagree i j
  · rintro ⟨i, hi⟩
    simp only [hst] at hi ⊢
    exact hpost ⟨i, hi⟩
  · intro hF hL hBud i
    simp only [hst]
    have hC : C ≤ 8 * C + 100 := by omega
    exact hfit hF hL (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hC) hC) hBud) i
  · intro t ht i
    apply gb_arith C (Nat.log2 w.n + L + Nat.size B)
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · rw [(hsim k).1 i]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        show Nat.size (Nat.pair L B) ≤ _
        have e1 := size_pair_le L B
        have e2 := nat_size_le_self L
        omega
      · simp only [hk, ↓reduceIte]
        have hs := hsize k (by omega) i
        generalize vRun P w (fun _ => encGuess L B) k i = s at hs ⊢
        generalize C * (Nat.log2 w.n + L + Nat.size B) + C = S at hs ⊢
        show Nat.size (Nat.pair 0 (Nat.pair 0 s)) ≤ _
        have e1 := size_pair_le 0 s
        have e2 := size_pair_le 0 (Nat.pair 0 s)
        simp only [Nat.size_zero] at e1 e2
        omega
    · rw [(hsim k).2 i]
      have hs := hsize k (by omega) i
      have ha := gb_size_le_log2 (gb_arr_le P w (vRun P w (fun _ => encGuess L B) k) i)
      have hd := gb_size_le_log2 (degree_le_n w (w.start i))
      generalize optCode (vArr P w (vRun P w (fun _ => encGuess L B) k) i) = a at ha ⊢
      generalize w.G.degree (w.start i) = d at hd ⊢
      generalize vRun P w (fun _ => encGuess L B) k i = s at hs ⊢
      generalize C * (Nat.log2 w.n + L + Nat.size B) + C = S at hs ⊢
      show Nat.size (Nat.pair 0 (Nat.pair 1 (Nat.pair s (Nat.pair a d)))) ≤ _
      have e1 := size_pair_le a d
      have e2 := size_pair_le s (Nat.pair a d)
      have e3 := size_pair_le 1 (Nat.pair s (Nat.pair a d))
      have e4 := size_pair_le 0 (Nat.pair 1 (Nat.pair s (Nat.pair a d)))
      simp only [Nat.size_zero, Nat.size_one] at e3 e4
      omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
