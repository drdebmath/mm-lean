module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.RankCtl

@[expose] public section

/-!
# Black hole search (tokens): the interpreter stops when the rank is below the fuel (shared)

Documented shared proof of the repeated `stops_of_rank` of `TokensInterpreterGoodIni.lean` and
`TokensInterpreterHalts.lean` (task #5083). The two files use different stack invariants `Good`
(the `GoodIni` one has the sharper `IsCi` shape below `cs0`-`cs2`) and their own copies of
`ExecStops`, so the induction is stated over an abstract invariant `G` and an abstract stop
predicate `E`, with the three facts it uses as hypotheses:

* `G` excludes the empty stack;
* `G` is kept by every control step of `step1`;
* `E (n + 1) m` holds for a nonempty stack once every control successor `m'` satisfies `E n m'`
  (the unfolding equation of `ExecStops`).

The rank drop at a control step is `Shared.RankCtl.rank_ctl`. Each file proves the three
hypotheses for its own `Good` and `ExecStops`, and keeps `stops_of_rank` as an application.
Source context: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) §3, pp. 32–37 (the frame
interpreter of the token protocol; helper only, no survey claim).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.BlackHoleSearch.Shared.StopsOfRank.stops_of_rank_gen` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Shared.StopsOfRank
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation
open MobilityMatters.Survey.BlackHoleSearch.Shared.RankCtl

/-- **Stopping from the rank, for any stack invariant.** If `G` excludes the empty stack and is kept
by control steps, and `E` satisfies the unfolding equation of `ExecStops` at nonempty stacks, then
from a memory with a `G` stack of rank below `n`, `E n` holds: the rank drops at every control step
(`rank_ctl`). -/
theorem stops_of_rank_gen (N Δ : ℕ) (v : NView) (G : List Fr → Prop) (E : ℕ → Mem → Prop)
    (hnil : ¬ G [])
    (hpres : ∀ (m m' : Mem) (f : Fr), G (f :: m.stk) → step1 N Δ v m f = .ctl m' → G m'.stk)
    (hE : ∀ (n : ℕ) (m : Mem) (fr : Fr) (rest : List Fr), m.stk = fr :: rest →
      (∀ m' : Mem, step1 N Δ v { m with stk := rest } fr = .ctl m' → E n m') → E (n + 1) m) :
    ∀ (n : ℕ) (m : Mem), G m.stk → rank v (bOf m) m.stk < n → E n m
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | n + 1, m, hg, hr => by
    cases hstk : m.stk with
    | nil => rw [hstk] at hg; exact (hnil hg).elim
    | cons fr rest =>
      apply hE n m fr rest hstk
      intro m' heq
      have hg' : G (fr :: ({ m with stk := rest } : Mem).stk) := hstk ▸ hg
      have hstep := hpres { m with stk := rest } m' fr hg' heq
      have hlt := rank_ctl N Δ v { m with stk := rest } m' fr heq
      have hb : bOf ({ m with stk := rest } : Mem) = bOf m := rfl
      rw [hb] at hlt
      rw [hstk] at hr
      exact stops_of_rank_gen N Δ v G E hnil hpres hE n m' hstep (by simp only at hlt; omega)

end MobilityMatters.Survey.BlackHoleSearch.Shared.StopsOfRank
