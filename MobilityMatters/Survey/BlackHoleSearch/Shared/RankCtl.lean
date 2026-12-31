module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Shared control-frame rank of the Dobrev token interpreter (cleanup, hub #5058)

One copy of `cost`, `pop`, `rank`, `bOf` and of the rank lemmas, in particular `rank_ctl` (the rank
drops at every control step of `step1`). They were proved identically in
`TokensInterpreterHalts` and `TokensInterpreterGoodIni`, which now re-export them under their old
names. Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) §3, pp. 32–37.

| statement | Lean name | status |
|---|---|---|
| rank of control frames drops at every `.ctl` step | `rank_ctl` | PROVED |
| rank bounds and monotonicity in the β flag | `cost_le`, `rank_le`, `pop_mono`, `rank_mono`, `route_ne` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Shared.RankCtl
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation

/-- Cost of a frame in the control-frame rank. -/
def cost : Fr → ℕ
  | .mainLoop => 9
  | .scan x here prog =>
    if prog then (if here then 4 else if x = 0 then 6 else 2)
    else (if here then 5 else if x = 0 then 7 else 3)
  | .ini0 => 2 | .ini1 _ => 3
  | .exStart _ _ => 4 | .exCand => 3 | .exBeta => 6 | .bGo _ _ => 5 | .bChk _ => 6
  | .exAfter => 4
  | .vStart => 3 | .vSr => 2 | .vLoop => 3 | .vFwd _ => 19 | .vBack _ => 18
  | .sus2 => 10 | .sus3 => 3 | .sus4 => 2
  | .r4go _ => 7 | .r4grab _ => 5 | .r4wake _ => 3 | .r4fin => 10
  | _ => 1

/-- Whether a control step of the frame may return into the frames below it. -/
def pop (v : NView) (b : Bool) : Fr → Bool
  | .home => true
  | .route ps => ps.isEmpty
  | .scan _ _ prog => prog
  | .cs0 l _ => decide (tok v none = 0) && decide (0 < tok v (some l))
  | .exStart _ _ | .exCand | .exBeta | .bGo _ _ | .bChk _ | .bWait _ | .bBack | .exAfter => true
  | .cyc _ _ left => decide (left = 0) || !b
  | .vOther | .grab0 | .sus2 | .sus3 | .sus4 | .sus5 | .wk0 | .wk1 => true
  | .r4go _ | .r4take | .r4grab _ | .r4wake _ => true
  | _ => false

/-- The control-frame rank of a stack. -/
def rank (v : NView) (b : Bool) : List Fr → ℕ
  | [] => 0
  | f :: rest => cost f + if pop v b f then rank v b rest else 0

/-- Whether the sequence β stored in the memory is nonempty. It is the argument `b` of `pop` and
`rank`: a `cyc` frame with an empty β returns at once, whatever its counter. -/
def bOf (m : Mem) : Bool := !m.ex.beta.isEmpty

/-- Every frame costs at most 19 (`vFwd` attains it). Used in `rank_le`. -/
theorem cost_le (f : Fr) : cost f ≤ 19 := by
  cases f <;> simp only [cost] <;> (try split_ifs) <;> omega

/-- The rank of any stack is at most 20 times its length; the stack need not be `Good`. With
`good_length` this gives the bound 160 used in `stops_of_good`. -/
theorem rank_le (v : NView) (b : Bool) : ∀ s : List Fr, rank v b s ≤ 20 * s.length
  | [] => by simp [rank]
  | f :: rest => by
    have h1 := cost_le f
    have h2 := rank_le v b rest
    simp only [rank, List.length_cons]
    split <;> omega

/-- A frame that may return when β is nonempty (`b = true`) may return for every `b`. Only `cyc`
depends on `b`, and an empty β makes it return. -/
theorem pop_mono (v : NView) (b : Bool) (f : Fr) (h : pop v true f = true) : pop v b f = true := by
  cases f <;> simp_all [pop]

/-- The rank of a stack for a nonempty β is at most its rank for any `b`, by `pop_mono`. Used in
the `exBeta` case of `rank_ctl`: that frame stores a new, nonempty β, so `b` may change there. -/
theorem rank_mono (v : NView) (b : Bool) : ∀ s : List Fr, rank v true s ≤ rank v b s
  | [] => le_rfl
  | f :: rest => by
    have ih := rank_mono v b rest
    simp only [rank]
    by_cases h : pop v true f = true
    · simp only [h, pop_mono v b f h, ↓reduceIte]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; split <;> omega

/-- The route from the homebase to a map node `x ≠ 0` (`h0`) whose index is below the length of
the map (`h`) is not empty. So the `route` frame pushed by `scan` moves before it returns, and
the rank sum stops at it. Used in the `scan` case of `rank_ctl`. -/
theorem route_ne (mp : List NodeRec) (x : ℕ) (h0 : x ≠ 0) (h : ¬ mp.length ≤ x) :
    ((pathSteps mp mp.length x).map Prod.fst).isEmpty = false := by
  obtain ⟨k, hk⟩ : ∃ k, mp.length = k + 1 := ⟨mp.length - 1, by omega⟩
  rw [hk]
  simp [pathSteps, h0]

/-- The rank strictly drops at every control step: if the frame `f` over the stack `m.stk` gives
`.ctl m'` (`h`), the rank of the new stack is below that of `f :: m.stk`. It holds for every
memory and view, without `Good`. The proof goes through the frames. The cases done by hand are
`scan`, `ini0`, `exBeta`, `bGo` and `cyc`, where the drop depends on the view (a port checked to
be empty), on the route, or on β. It is the decrease in `stops_of_rank`. -/
theorem rank_ctl (N Δ : ℕ) (v : NView) (m m' : Mem) (f : Fr) (h : step1 N Δ v m f = .ctl m') :
    rank v (bOf m') m'.stk < rank v (bOf m) (f :: m.stk) := by
  cases f
  case scan x here prog =>
    cases here <;> cases prog <;>
      simp only [step1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h <;>
      repeat' split at h
    all_goals (try cases h)
    all_goals first
      | (obtain hp := ‹List.find? _ _ = some _›
         have := List.find?_some hp
         simp only [decide_eq_true_eq] at this
         simp [rank, cost, pop, push, bOf, this.2])
      | (by_cases hx : x = 0
         · subst hx; simp [rank, cost, pop, push, bOf] <;> (try split) <;> omega
         · simp [rank, cost, pop, push, bOf, route_ne _ _ hx ‹¬ m.map.length ≤ x›, hx] <;> omega)
      | (simp [rank, cost, pop, push, bOf] <;> omega)
      | (simp [rank, cost, pop, push, bOf]; split <;> omega)
  case ini0 =>
    simp only [step1] at h
    repeat' split at h
    all_goals (try cases h)
    all_goals (simp [rank, cost, pop, push, bOf]; try (intro; omega))
  case exBeta =>
    simp only [step1] at h
    cases h
    have := rank_mono v (bOf m) m.stk
    simp only [bOf] at this
    simp [rank, cost, pop, push, bOf, mkBeta]
    omega
  case bGo j lp =>
    simp only [step1] at h
    repeat' split at h
    all_goals (try cases h)
    all_goals first
      | (have hl : m.ex.beta ≠ [] := by
           intro he; simp_all
         have hj : ¬ m.ex.beta.length = 0 := by
           intro he; simp_all
         simp [rank, cost, pop, push, bOf, hl, hj]; omega)
      | (simp [rank, cost, pop, push, bOf]; omega)
      | (simp_all [rank, cost, pop, push, bOf]; omega)
  case cyc fwd j left =>
    simp only [step1] at h
    repeat' split at h
    all_goals (try cases h)
    rename_i h1
    rcases h1 with h1 | h1
    · simp [rank, cost, pop, bOf, h1]
    · simp [rank, cost, pop, bOf, List.length_eq_zero_iff.mp h1]
  all_goals
    simp only [step1] at h
    repeat' split at h
    all_goals (try cases h)
    all_goals first
      | (simp [rank, cost, pop, push, bOf, addNode, addQuasi] <;> omega)
      | (simp [rank, cost, pop, bOf]; split <;> omega)

end MobilityMatters.Survey.BlackHoleSearch.Shared.RankCtl
