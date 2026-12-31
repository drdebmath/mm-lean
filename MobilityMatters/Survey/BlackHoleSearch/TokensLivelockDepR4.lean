module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.DobrevInitializeDeparturesStop
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockR4Entry
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockR4Rank

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43): rule R4 (p. 35) departures: r4fin on the stack, no grab frame

Piece of hub #3213 (`TokensLivelockMainTail.dobrev_other_departures_stop`).

Proof (Lemma 14, the R4 case): take `Tp` past the time the places stop changing. From `Tp` on,
every event keeps the places, so the R4 entry potential `ν` of each agent (hub #3316) is a
non-increasing sequence of natural numbers, constant from some time on; after the supremum of
those times no agent enters R4 (an entry lowers `ν` strictly). Then the run rank `μ` (hub
#3317), taken as `0` outside R4, is non-increasing for each agent and constant from some time
on. After the supremum of those times a departure in this category (an `r4fin` frame in the new
memory, no grab frame, no Explore/Verify frame) is by an agent already inside R4 before the
event and would lower `μ` strictly: contradiction. The map hypothesis and the scheduler are not
needed for this category.

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), rule R4 (p. 35) departures: r4fin on the stack, no grab frame | `dobrev_r4_departures_stop` | PROVED |
| a non-increasing sequence of naturals is eventually constant | `nat_eventually_const` | PROVED |
| R4 entries lower a potential on a frozen board | `TokensLivelockR4Entry.dobrev_r4_entry_potential` | PROVED (hub #3316) |
| rank of an R4 run on a frozen board | `TokensLivelockR4Rank.dobrev_r4_run_rank` | PROVED (hub #3317) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockDepR4
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- A non-increasing sequence of natural numbers is eventually constant. -/
theorem nat_eventually_const (a : ℕ → ℕ) (T : ℕ) (h : ∀ t, T ≤ t → a (t+1) ≤ a t) :
    ∃ s, T ≤ s ∧ ∀ t, s ≤ t → a t = a s := by
  exact Shared.DobrevInitializeDeparturesStop.nat_eventually_const a T h

/-- Agent `i` is inside rule R4: its memory decodes and holds an `r4fin` frame. -/
def InR4 (w : GraphInst) (c : Configuration w (delta w + 1)) (i : Fin (delta w + 1)) : Prop :=
  ∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧ Fr.r4fin ∈ m.stk

/-- **Lemma 14 (p. 43), the rule R4 (p. 35) departures.** Dobrev et al. (2013), team of
`Δ + 1` agents (`delta w + 1`), black hole `b ≠ w.h` (the homebase), execution `e` of
`dobrevProtocol w`. Assume the places (node centres and ports) are eventually frozen
(`hplaces`: from some `T` on, no event changes `resources.places`). Then from some time `T` on,
there is no *R4 departure*: if the agent `e.selected t` of event `t` is in transit through
port `p` after the event (it left its node by port `p`), its new state decodes to a memory `m`
with an `r4fin` frame on the stack (it is inside R4) and no Grab-Token frame
(`grab0`–`grab3`), then the stack also holds an Explore/Verify frame (`exAfter`, `exStart`,
`exBeta`, `bGo`, `bChk` or `bBack`). The disjunction is exactly the departures excluded from
this category; the other categories are handled by the sibling pieces of hub #3213.

Proof role: one of the departure categories of
`TokensLivelockMainTail.dobrev_other_departures_stop` (hub #3213). The proof uses only
`hplaces`, the entry potential `ν` (`TokensLivelockR4Entry.dobrev_r4_entry_potential`: on a
frozen board `ν` never rises and drops when an agent enters R4) and the run rank `μ`
(`TokensLivelockR4Rank.dobrev_r4_run_rank`: inside R4 `μ` never rises and drops at an own
departure of this category), each via `nat_eventually_const`. The scheduler `hs` and the
map-stability hypothesis `hmap` are kept for the interface of #3213 and are not used. -/
theorem dobrev_r4_departures_stop (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (hplaces : ∃ T, ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (hmap : ∃ T, ∀ t, T ≤ t → ∀ i m m',
      Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m →
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state i) = some m' →
      m'.map = m.map) :
    ∃ T, ∀ t, T ≤ t → ∀ p m,
      (e.config (t+1)).agents.status (e.selected t) = .transit p →
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state (e.selected t)) = some m →
      Fr.r4fin ∈ m.stk →
      (m.stk.any fun | .grab0 | .grab1 | .grab2 | .grab3 => true | _ => false) = false →
      Fr.exAfter ∈ m.stk ∨
      (m.stk.any fun
        | .exStart _ _ | .exBeta | .bGo _ _ | .bChk _ | .bBack => true
        | _ => false) = true := by
  classical
  have _ := hs
  have _ := hmap
  obtain ⟨ν, hν⟩ := TokensLivelockR4Entry.dobrev_r4_entry_potential w b hb
  obtain ⟨μ, hμ⟩ := TokensLivelockR4Rank.dobrev_r4_run_rank w b hb
  obtain ⟨Tp, hTp⟩ := hplaces
  have hνs := fun t (ht : Tp ≤ t) (i : Fin (delta w + 1)) =>
    hν (e.config t) (e.config (t+1)) (e.selected t) i (e.death t)
      (execution_reachable e t) (e.next t) (hTp t ht)
  have hμs := fun t (ht : Tp ≤ t) (i : Fin (delta w + 1)) =>
    hμ (e.config t) (e.config (t+1)) (e.selected t) i (e.death t)
      (execution_reachable e t) (e.next t) (hTp t ht)
  -- the entry potential is eventually constant for every agent
  have h1 : ∀ i, ∃ s, Tp ≤ s ∧ ∀ t, s ≤ t → ν (e.config t) i = ν (e.config s) i := fun i =>
    nat_eventually_const (fun t => ν (e.config t) i) Tp (fun t ht => (hνs t ht i).1)
  choose s1 hs1a hs1b using h1
  have hS1 : ∀ i, s1 i ≤ Finset.univ.sup s1 := fun i => Finset.le_sup (Finset.mem_univ i)
  -- hence no agent enters R4 after `sup s1`
  have hnoent : ∀ t, Finset.univ.sup s1 ≤ t → ∀ i,
      InR4 w (e.config (t+1)) i → InR4 w (e.config t) i := by
    intro t ht i h'
    by_contra h0
    have hlt := (hνs t (le_trans (hs1a i) (le_trans (hS1 i) ht)) i).2 h0 h'
    rw [hs1b i t (le_trans (hS1 i) ht), hs1b i (t+1) (by have := hS1 i; omega)] at hlt
    exact lt_irrefl _ hlt
  -- the run rank, `0` outside R4, is then non-increasing and eventually constant
  let μ' : ℕ → Fin (delta w + 1) → ℕ := fun t i =>
    if InR4 w (e.config t) i then μ (e.config t) i else 0
  have h2 : ∀ i, ∃ s, Finset.univ.sup s1 ≤ s ∧ ∀ t, s ≤ t → μ' t i = μ' s i := fun i =>
    nat_eventually_const (fun t => μ' t i) (Finset.univ.sup s1) (fun t ht => by
      show μ' (t+1) i ≤ μ' t i
      by_cases hc' : InR4 w (e.config (t+1)) i
      · have hc := hnoent t ht i hc'
        have ea : μ' (t+1) i = μ (e.config (t+1)) i := ite_eq_left_of_eq_true _ _ (eq_true hc')
        have eb : μ' t i = μ (e.config t) i := ite_eq_left_of_eq_true _ _ (eq_true hc)
        rw [ea, eb]
        exact (hμs t (le_trans (hs1a i) (le_trans (hS1 i) ht)) i hc hc').1
      · have ea : μ' (t+1) i = 0 := ite_eq_right_of_eq_false _ _ (eq_false hc')
        rw [ea]
        exact Nat.zero_le _)
  choose s2 hs2a hs2b using h2
  refine ⟨Finset.univ.sup s2, fun t ht p m htr hm hr4 hgr => ?_⟩
  by_contra hno
  have hle : s2 (e.selected t) ≤ Finset.univ.sup s2 := Finset.le_sup (Finset.mem_univ _)
  have hc' : InR4 w (e.config (t+1)) (e.selected t) := ⟨m, hm, hr4⟩
  have hge : Finset.univ.sup s1 ≤ t := le_trans (hs2a _) (le_trans hle ht)
  have hc := hnoent t hge _ hc'
  have hlt := (hμs t (le_trans (hs1a (e.selected t)) (le_trans (hS1 (e.selected t)) hge)) (e.selected t) hc hc').2 rfl
    p m htr hm hgr hno
  have e1 := hs2b (e.selected t) t (by omega)
  have e2 := hs2b (e.selected t) (t+1) (by omega)
  have ea : μ' (t+1) (e.selected t) = μ (e.config (t+1)) (e.selected t) := ite_eq_left_of_eq_true _ _ (eq_true hc')
  have eb : μ' t (e.selected t) = μ (e.config t) (e.selected t) := ite_eq_left_of_eq_true _ _ (eq_true hc)
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockDepR4
