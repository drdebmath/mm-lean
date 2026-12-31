module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTokens
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GStep
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GMinorTok
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GMajorTok
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTiming
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTell

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: soundness (hub task #3435 split)

No agent of the protocol `KnowsKT5GProtocol` ever reports a wrong ring size. The three ways to
learn `n`: (1) token count of a sweep (`KnowsKT5GTokens.tok_period`: the `(k+1)`-st sighting
is `n` moves after the first); (2) the majors' timing rule (blocked in every round between
consecutive meetings `m0 < m1`, `m1 - m0 > 2` ⇒ the missing edge was the majors' clockwise edge
throughout, the minor's trip is forced and `m1 - m0 = 2n`; a stopped minor gives gap `2`);
(3) TellN (the count on the meeting node never drops in rounds `m + 2 .. τ` and drops in round
`τ + 1`). Proof by strong induction on the round, with the lockstep invariant of the majors
(same node and same fields except the rank while in modes `0`, `1`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithms 4-6, Lemma 3 (soundness part) | `protocol_sound` | PROVED (from `nv_correct`) |
| induction on the round over the four ways `nv` is set | `nv_correct` | PROVED; uses `KnowsKT5GStep` (#3490), `KnowsKT5GMinorTok` (#3492), `KnowsKT5GMajorTok` (#3493), `KnowsKT5GTiming` (#3494), `KnowsKT5GTell` (#3495; with `KnowsKT5GLockstep` #3491) |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GSound

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-- **The ring-size invariant**: up to round `T`, every agent knows no ring size or `n`. -/
theorem nv_correct {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) :
    ∀ T, ∀ t ≤ T, ∀ j, (PSt.dec ((c t).st j)).nv = 0 ∨ (PSt.dec ((c t).st j)).nv = n := by
  intro T
  induction T with
  | zero =>
    intro t ht j
    obtain rfl : t = 0 := by omega
    obtain ⟨s, hs', hinv⟩ := run_inv hs hc 0 j
    left
    rw [hs', dec_enc]
    have := hinv.2.2.2.2.2.2.2.1
    omega
  | succ T ih =>
    intro t ht j
    rcases Nat.lt_or_ge t (T + 1) with hlt | hge
    · exact ih t (by omega) j
    obtain rfl : t = T + 1 := by omega
    by_cases h0 : (PSt.dec ((c T).st j)).nv = 0
    · by_cases h1 : (PSt.dec ((c (T + 1)).st j)).nv = 0
      · exact Or.inl h1
      · right
        rcases KnowsKT5GStep.nv_fresh hs hc T j h0 h1 with
          ⟨hr, hm, ha, hb, he⟩ | ⟨hr, hm, ha, he⟩ | ⟨hr, hm, h1t, hb, he⟩ |
            ⟨hr, hm, ha, hp, hl, hab, hb, hg, he⟩
        · rcases KnowsKT5GMinorTok.minor_tok_sound hs hc T j hr hm h0 ha hb with h | h
          · rw [he] at h; exact absurd h h1
          · rw [← he, h]
        · rw [he]; exact KnowsKT5GTell.tell_sound hs hc T j hr hm h0 ha ih
        · rcases KnowsKT5GMajorTok.major_tok_sound hs hc T j hr hm h1t h0 hb with h | h
          · rw [he] at h; exact absurd h h1
          · rw [← he, h]
        · rw [he]; exact KnowsKT5GTiming.timing_sound hs hc T j hr hm h0 ha hp hl hab hb hg
    · right
      rw [KnowsKT5GStep.nv_persist hs hc T j h0]
      exact (ih T le_rfl j).resolve_left h0

/-- **Soundness**: every reported ring size is `n`. -/
theorem protocol_sound {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) :
    ∀ t i v, pOut k ((c t).st i) = some v → v = n := by
  intro t i v hv
  have key := nv_correct hs hc t t le_rfl i
  revert hv key
  unfold pOut
  generalize PSt.dec ((c t).st i) = S
  intro hv key
  by_cases h : S.nv = 0
  · simp only [h, ↓reduceIte] at hv
    exact absurd hv (by simp)
  · simp only [h, ↓reduceIte] at hv
    rw [← Option.some.inj hv]
    exact key.resolve_left h

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GSound
