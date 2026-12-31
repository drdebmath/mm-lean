module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Explicit waits list occupied places

Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013), Lemma 14, p. 43.

| source | Lean name | status |
|---|---|---|
| Lemma 14, p. 43 | `step1_plain_wait_occupied` | PROVED (frame lemma: every `wait` of `step1` with no token operation has a non-empty waiting set of places that hold tokens) |

Proof: case split on the frame and on the branches of `step1`. Only `ini0`, `cs0`, `bWait`,
`vH`, `vSrWait`, `vOther`, `vH13`, `sus0`, `sus4` and `sus5` return a wait with no operation;
each lists places whose positivity is the branch condition, or (in `vH13`, `sus0`) the
`List.find?` hit, via `List.find?_some`; the optional port `some 0` of `sus4` is listed only
when `0 < tok v (some 0)` was checked.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolLivelockWaitPlaces
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation

/-- Frame lemma for Lemma 14 (p. 43). If `step1 N Δ v m fr` returns an action with no token operation (`none`), the move `.wait`, waiting list `wf` and new memory `m'`, then `wf` is non-empty and every place `p ∈ wf` holds a token in the view: `0 < tok v p`. It holds for every frame `fr`, bounds `N` and `Δ`, view `v` and memory `m`. -/
theorem step1_plain_wait_occupied {N Δ : ℕ} {v : NView} {m m' : Mem}
    {fr : Fr} {wf : List (Option ℕ)}
    (h : step1 N Δ v m fr = .act none .wait wf m') :
    wf ≠ [] ∧ ∀ p ∈ wf, 0 < tok v p := by
  cases fr <;> simp only [step1] at h <;> repeat' split at h
  all_goals (try (cases h; done))
  all_goals (cases h)
  all_goals (refine ⟨by simp, fun p hp => ?_⟩)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    first
    | (rcases hp with rfl | rfl <;> simp_all <;> omega)
    | (subst hp
       have hfs := List.find?_some ‹List.find? _ _ = some _›
       simpa using hfs)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolLivelockWaitPlaces
