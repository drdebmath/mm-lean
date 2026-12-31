module

public import MobilityMatters.Papers.Dobrev2006TimeCount

@[expose] public section

/-!
# [Dobrev2006Searching] Theorem 3.6, as adapted: `Ω(n²)` moves with `Δ + 1` agents

`proof/bhs-time-lower-bound.md`.  For `d ≥ 4` and `M ≥ 3`: let a protocol with ports `Fin d` and
`1 ≤ k ≤ d + 1` agents solve (covering goal) every ring of fan cells `ring c hub hc` (simple,
2-connected, maximum degree at most `d`, `2Md + 2` nodes) from the home base, wherever the black
hole is.  Then on the final ring of the adversary (black hole at `bh`) some fair schedule forces
at least `(M - 2)(2M - 5)` moves before the goal is met.

The proof: the adversary's play (`vrun`), the invariant (`inv_vrun`), the agreement with the final
graph (`agree`); Case 1: if the game never ends, the protocol fails on a witness ring
(`game_ends`); Case 2: the game ends, the goal is not met before its end (`not_solved_early`), and
before the end at least `Σ_{n=1}^{F-1} (n + 1)` moves are made (`count`), `F = 2M - 4`.
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {M d : ℕ}

lemma sum_flips (F : ℕ) : F * (F - 1) ≤ 2 * ∑ n ∈ Finset.Ico 1 F, (n + 1) := by
  have h1 := Finset.sum_range_id_mul_two F
  have h2 : ∑ n ∈ Finset.range F, n ≤ ∑ n ∈ Finset.Ico 1 F, (n + 1) := by
    rcases Nat.eq_zero_or_pos F with rfl | hF
    · simp
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hF]
      simp only [zero_add]
      exact Finset.sum_le_sum fun n _ => Nat.le_succ n
  omega

open Classical in
/-- **The lower bound for teams below `2 (d - 1)`** ([Balamohan2016Tokens] Theorem 3: "the same
proof with a bit more careful analysis"): `lower_bound` with `k + 3 ≤ 2 d`. -/
theorem lower_bound_wide {S W : Type*} (hd : 4 ≤ d) (hM : 3 ≤ M) (P : Protocol S W d) (k : ℕ)
    (hk : 0 < k) (hk1 : k + 3 ≤ 2 * d)
    (hsolve : ∀ (c : Cfg M d) (hub : Nd M d → Bool) (hc : c.Ok) (b : Nd M d), b ≠ .home →
      SolvesCover (ring c hub hc) .home b P k) :
    ∃ (hub : Nd M d → Bool) (σ : ℕ → Fin k × Bool), Fair σ ∧ ∀ T,
      SolvedCover (net (ring (cF M d) hub (cF_ok (by omega) hd))) .bh
        (run (net (ring (cF M d) hub (cF_ok (by omega) hd))) .bh .home P σ T) →
      (M - 2) * (2 * M - 5) ≤
        ((Finset.range T).filter (fun t => IsMv
          (run (net (ring (cF M d) hub (cF_ok (by omega) hd))) .bh .home P σ t)
          (run (net (ring (cF M d) hub (cF_ok (by omega) hd))) .bh .home P σ (t + 1))
          (σ t).1)).card := by
  set hcF : (cF M d).Ok := cF_ok (by omega) hd
  set F := 2 * M - 4 with hFdef
  have hF : F + 4 ≤ 2 * M := by omega
  have hF1 : 1 ≤ F := by omega
  have hend := game_ends hcF P F hk hF hF1 (fun c hc b hb => hsolve c _ hc b hb)
  refine ⟨hubOf (dinf hcF P F hk), σF hcF P F hk, fair_of_ended hcF P F hk _ hend.choose_spec,
    fun T hT => ?_⟩
  -- the goal is met only after the end of the game
  have hE : Ended F (vrun hcF P F hk T).ph := by
    by_contra hnE
    exact not_solved_early hcF P F hk hF hF1 (fun b hb => hsolve _ _ hcF b hb) T hnE hT
  have hle : ftime hcF P F hk hF hF1 hend F ≤ T :=
    Nat.find_min' (ex_flips hcF P F hk hF hF1 hend F) (by
      unfold Ended at hE; unfold nflips; simp only [min_self]; exact hE)
  have hc := count_wide hcF P F hk hF hF1 hend hk1
  have hsub : (Finset.range (ftime hcF P F hk hF hF1 hend F)).filter (fun s =>
      IsMv (R hcF P F hk s) (R hcF P F hk (s + 1)) (σF hcF P F hk s).1) ⊆
      (Finset.range T).filter (fun t => IsMv
          (run (net (ring (cF M d) (hubOf (dinf hcF P F hk)) hcF)) .bh .home P (σF hcF P F hk) t)
          (run (net (ring (cF M d) (hubOf (dinf hcF P F hk)) hcF)) .bh .home P (σF hcF P F hk) (t + 1))
          (σF hcF P F hk t).1) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    exact ⟨lt_of_lt_of_le hs.1 hle, hs.2⟩
  have hs2 := sum_flips F
  have hF2 : F * (F - 1) = 2 * ((M - 2) * (2 * M - 5)) := by
    rw [hFdef]
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
    simp only [show 2 * (m + 3) - 4 = 2 * m + 2 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
      show m + 3 - 2 = m + 1 by omega, show 2 * (m + 3) - 5 = 2 * m + 1 by omega]
    ring
  have := Finset.card_le_card hsub
  omega

open Classical in
/-- **The lower bound** ([Dobrev2006Searching] Theorem 3.6, as adapted). -/
theorem lower_bound {S W : Type*} (hd : 4 ≤ d) (hM : 3 ≤ M) (P : Protocol S W d) (k : ℕ)
    (hk : 0 < k) (hk1 : k ≤ d + 1)
    (hsolve : ∀ (c : Cfg M d) (hub : Nd M d → Bool) (hc : c.Ok) (b : Nd M d), b ≠ .home →
      SolvesCover (ring c hub hc) .home b P k) :
    ∃ (hub : Nd M d → Bool) (σ : ℕ → Fin k × Bool), Fair σ ∧ ∀ T,
      SolvedCover (net (ring (cF M d) hub (cF_ok (by omega) hd))) .bh
        (run (net (ring (cF M d) hub (cF_ok (by omega) hd))) .bh .home P σ T) →
      (M - 2) * (2 * M - 5) ≤
        ((Finset.range T).filter (fun t => IsMv
          (run (net (ring (cF M d) hub (cF_ok (by omega) hd))) .bh .home P σ t)
          (run (net (ring (cF M d) hub (cF_ok (by omega) hd))) .bh .home P σ (t + 1))
          (σ t).1)).card :=
  lower_bound_wide hd hM P k hk (by omega) hsolve

end MobilityMatters.Papers.Dobrev2006TimeLower
